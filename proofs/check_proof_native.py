#!/usr/bin/env python3
"""Replay an executable Core mutation witness. Never execute submitted code or a supplied proof."""
import argparse
from collections import Counter
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PACKET = 'proofs/proof-native.json'
OPS = {'append_to': 4, 'set_at': 5, 'push_to': 6}
START = b'{ let __pn_dst = '
INDEX = b'; let __pn_index = '
ITEM = b'; let __pn_item = '
CLOSE = {b'; host::' + name.encode() + b'(__pn_dst, ' +
         (b'__pn_index, ' if tag == 5 else b'') + b'__pn_item)? }': name for name, tag in OPS.items()}
DELIMITERS = re.compile(b'|'.join(map(re.escape, (START, INDEX, ITEM, *CLOSE))))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return sha256(data).hexdigest()


def unique(items):
    result = dict(items)
    require(len(items) == len(result), 'duplicate evidence field')
    return result


def load(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def erase(code):
    """Invert only the three reserved templates, retaining all other emitted bytes.

    This is not a Rust parser. Its input must be the exact regenerated Core backend
    output: v_ names, byte-array literals, no source text except initial path comments.
    """
    prefix = code.index(b'\nmod m_') + 1
    data = code[prefix:]
    result = bytearray(code[:prefix])
    stack, sites = [], Counter()
    cursor = 0
    for token in DELIMITERS.finditer(data):
        part = data[cursor:token.start()]
        require(not re.search(rb'host::(?:append_to|set_at|push_to)\(', part), 'uncovered primitive')
        result.extend(part)
        cursor = token.end()
        text = token[0]
        if text == START:
            stack.append((token.start(), result, []))
            result = bytearray()
            continue
        require(stack and result, 'orphan normal-form step')
        start, parent, args = stack[-1]
        if text == INDEX or text == ITEM:
            require(not args or (len(args) == 1 and text == ITEM and args[0][0] == INDEX), 'operand order')
            args.append((text, result))
            result = bytearray()
            continue
        name = CLOSE[text]
        require([step for step, _ in args] == ([INDEX, ITEM] if name == 'set_at' else [ITEM]), 'wrong registers')
        stack.pop()
        sep = b',' if name == 'push_to' else b', '
        parent.extend(b'host::' + name.encode() + b'(')
        for _, operand in args:
            parent.extend(operand)
            parent.extend(sep)
        parent.extend(result)
        parent.extend(b')?')
        sites[name, sha(memoryview(data)[start:cursor])] += 1
        result = parent
    require(not stack, 'incomplete normalization')
    require(not re.search(rb'host::(?:append_to|set_at|push_to)\(', data[cursor:]), 'uncovered primitive')
    result.extend(data[cursor:])
    return result, sites


def inventory(packet):
    functions = {row['function']: row for row in packet['functions']}
    require(len(functions) == len(packet['functions']), 'duplicate function')
    sites, schedules, locations = Counter(), Counter(), Counter()
    for name, row in functions.items():
        module = name.split('.')[0]
        for i, event in enumerate(row['events']):
            if event['kind'] in ('call', 'write', 'collection'):
                continue
            op = event['op']
            require(event['kind'] == 'mutation' and op in OPS and event['target'], 'unknown mutation')
            a, b = event['index_events']
            c, d = event['item_events']
            require(0 <= a <= b == c <= d == i and (op == 'set_at' or a == b), 'operand interval mismatch')
            steps = tuple(event['steps'])
            require(0 < len(steps) <= 4 and all(type(x) is int and 1 <= x <= 6 for x in steps), 'bad opcode')
            sites[op, event['lowered_sha256']] += 1
            schedules[OPS[op], steps] += 1
            locations[module, event['line'], steps] += 1
    require(sites or any(e['kind'] in ('write', 'call') for f in functions.values() for e in f['events']),
            'no compositions or writes in this closure')
    return sites, schedules, locations


def overlap(left, right):
    return left == right or left.startswith(right + '.') or right.startswith(left + '.')


def paths(value):
    """Injectively number identifiers within a rule, preserving prefix comparisons.
    Alpha-equivalent substitutions share one kernel check. Only integers enter Lean.
    """
    ids = {}

    def encode(v):
        if isinstance(v, str):
            require(re.fullmatch(r'[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*', v), 'invalid write path')
            return [ids.setdefault(part, len(ids)) for part in v.split('.')]
        if isinstance(v, dict):
            return [(encode(root)[0], encode(place)) for root, place in v.items()]
        return [encode(place) for place in v]

    return [encode(arg) for arg in value]


def loans(arguments, effects, rules):
    active = []
    end = None
    modes = {'shared': 1, 'exclusive': 2, 'move': 3}
    for arg in arguments:
        start, stop = arg['events']
        require(0 <= start <= stop <= len(effects) and (end is None or start == end),
                'argument evaluation interval mismatch')
        end = stop
        if arg['access'] == 'copy' or arg['place'] is None:
            continue
        mode, place = modes[arg['access']], arg['place']
        conflicts = [(m, p) for m, p in active if m != 1 or mode != 1]
        later = sorted({p for group in effects[stop:] for p in group})
        require(not any(overlap(place, p) for _, p in conflicts) and not any(overlap(place, p) for p in later),
                f'overlapping argument loan: {place}')
        held, others, writes = paths((place, [p for _, p in active], later))
        peers = [(other, path) for (other, _), path in zip(active, others)]
        rules['loan', f'{mode} {held} {peers} {writes}'] += 1
        active.append((mode, place))
    require(end is None or end == len(effects), 'incomplete argument evaluation')


# Arithmetic and range preconditions are checked by the host, not assumed
# by the caller. A guard list is ordered; only success commits the update.
GUARDS = {
    'seq': ('nonnegative', 'count_limit', 'byte_budget'),
    'bytes': ('nonnegative', 'count_limit'),
    'at': ('nonnegative', 'index_lt_length'),
    'get': ('nonnegative', 'index_lt_length'),
    'append_to': ('tick', 'capacity', 'reserve'),
    'push_to': ('tick', 'byte', 'capacity', 'reserve'),
    'set_at': ('tick', 'nonnegative', 'index_lt_length'),
    'pop': ('tick', 'not_empty'),
    'truncate': ('tick', 'nonnegative', 'length_bound'),
    'append_bytes_to': ('tick', 'start', 'count', 'end', 'range', 'capacity', 'reserve'),
}
OWNED = {'append': 'append_to', 'push': 'push_to', 'replace': 'set_at'}


def contracts(packet, requested):
    functions = {row['function']: row for row in packet['functions']}
    require(set(requested) <= functions.keys(), 'unknown requested function')
    graph = {name: {e['callee'] for e in f['events'] if e['kind'] == 'call'} for name, f in functions.items()}
    require(all(children <= functions.keys() for children in graph.values()), 'unresolved callee')
    uses, obligations = Counter(), Counter()
    reports = {name: dict(may_write=functions[name]['may_write'], contract_sha256=functions[name]['contract_sha256'],
                          consumers=[], frames=[]) for name in requested}
    affected = 0
    per_function, primitives, access = {}, Counter(), Counter()
    for name in TopologicalSorter(graph).static_order():
        row = functions[name]
        roots = [p['name'] for p in row['parameters'] if p['access'] == 'exclusive']
        effects = []
        direct, calls = set(), {}
        rules = Counter()
        for event in row['events']:
            if event['kind'] == 'collection':
                op = event['op']
                require(op in ('seq', 'bytes', 'get', 'at', *OWNED), 'unknown collection operation')
                require(event['type'] == 'Bytes' if op in ('bytes', 'get', 'push') else
                        event['type'].startswith('Seq['), 'collection type mismatch')
                primitives[op] += 1
                effects.append([])
                continue
            if event['kind'] == 'call':
                callee = event['callee']
                target = functions[callee]
                require(event['contract_sha256'] == target['contract_sha256'], f'{name}: stale contract for {callee}')
                require(event['result'] == target['result'], f'{name}: call result mismatch')
                bindings = {}
                for arg, param in zip(event['arguments'], target['parameters'], strict=True):
                    require(all(arg[k] == param[k] for k in ('type', 'access')), f'{name}: call contract mismatch')
                    if param['access'] == 'exclusive':
                        place = arg['place']
                        require(place, f'{name}: missing exclusive argument')
                        bindings[param['name']] = place
                    access[param['access']] += 1
                loans(event['arguments'], effects, rules)
                mapped = []
                for path in target['may_write']:
                    root, dot, suffix = path.partition('.')
                    require(root in bindings, f'{name}: unbound write {path}')
                    mapped.append(bindings[root] + dot + suffix)
                writes, pairs, actual = paths((target['may_write'], bindings, mapped))
                rules['call', f'{writes} {pairs} {actual}'] += 1
                # A body can repeat any event. Collapse identical permissions,
                # not occurrences or the ordered per-argument checks above.
                calls[tuple(target['may_write']), tuple(bindings.items())] = (target['may_write'], bindings)
                effects.append(mapped)
                uses[callee] += 1
                if callee in reports:
                    reports[callee]['consumers'].append(dict(caller=name, line=event['line'], bindings=bindings,
                                                            may_write=mapped))
                continue
            if event['kind'] == 'mutation':
                first, middle = event['index_events']
                _, last = event['item_events']
                operands = sorted({path for group in effects[first:last] for path in group})
                target = event['target']
                require(not any(overlap(target, p) for p in operands), f'{name}:{event["line"]}: operand writes {target}')
                dst, writes = paths((target, operands))
                rules['frame', f'{dst} {writes}'] += 1
                affected += bool(operands)
                if name in reports:
                    reports[name]['frames'].append(dict(line=event['line'], target=target, op=event['op'],
                        index_writes=sorted({p for group in effects[first:middle] for p in group}),
                        item_writes=sorted({p for group in effects[middle:last] for p in group}),
                        checks_after_operands=GUARDS[event['op']], failure_preserves=target,
                        possible_retained_operand_writes=operands))
            else:
                require(event['kind'] == 'write' and event['op'] in ('assign', 'pop', 'truncate', 'append_bytes_to'),
                        f'{name}: unknown write event')
            if event['op'] != 'assign':
                primitives[event['op']] += 1
            direct.add(event['target'])
            effects.append([event['target']])
        all_writes = sorted({path for group in effects for path in group})
        exported = [path for path in all_writes if path.partition('.')[0] in roots]
        require(exported == row['may_write'], f'{name}: incomplete or excessive write summary')
        # One identifier table for the entire body. Lean derives the exported
        # frame from direct events and callee formals, not our flattened union.
        formal, local, edges, claimed = paths((roots, sorted(direct), calls.values(), row['may_write']))
        rules['body', f'{[p[0] for p in formal]} {local} {list(map(tuple, edges))} {claimed}'] += 1
        obligations.update(rules)
        per_function[name] = rules
        payload = {k: v for k, v in row.items() if k != 'contract_sha256'}
        digest = sha(json.dumps(payload, sort_keys=True, ensure_ascii=False, separators=(',', ':')).encode())
        require(digest == row['contract_sha256'], f'{name}: contract digest mismatch')
    return obligations, per_function, dict(calls=uses.total(), distinct_callees=len(uses),
        reused_calls=uses.total() - len(uses), access=access, sites_with_operand_writes=affected,
        collections={op: dict(occurrences=n, checks=GUARDS[OWNED.get(op, op)]) for op, n in primitives.items()},
        selected=reports)


def compare_effects(packet, code):
    expected = Counter()
    for row in packet['functions']:
        for event in row['events']:
            if event['kind'] == 'collection':
                continue
            if event['kind'] == 'call':
                args = ','.join(a['place'] for a in event['arguments'] if a['access'] == 'exclusive') or '-'
                key = ('call', event['callee'], args)
            else:
                key = ('write', event['op'], event['target'])
            expected[row['function'], *key] += 1
    marker = re.compile(rb'/\* ral\.effects\.v2 fn=([\w.]+) (?:call=([\w.]+) args=([\w.,-]+)|write=(\w+) dst=([\w.]+)) \*/ ')
    observed = Counter()
    for fn, call, args, op, dst in marker.findall(code):
        key = ('call', call.decode(), args.decode()) if call else ('write', op.decode(), dst.decode())
        observed[fn.decode(), *key] += 1
    if expected != observed:
        raise ValueError(f'self-hosted effect drift: missing {next(iter(expected - observed), None)}, '
                         f'extra {next(iter(observed - expected), None)}')
    return marker.sub(b'', code)


def check_self_hosted(directory, pin, packet, locations, sites):
    raw = (directory / 'compiler-closure.json').read_bytes()
    require(sha(raw) == pin, 'wrong self-hosted closure pin')
    closure = json.loads(raw, object_pairs_hook=unique)
    require(closure['producer_kind'] == 'ral-self-hosted' and closure['sources'] == packet['sources'] and
            closure['source_sha256'] == packet['source_sha256'] and
            load(directory / 'core-result.json')['passed'] is True, 'different or failed self-hosted input')
    code = (directory / 'src/main.rs').read_bytes()
    require(sha(code) == closure['generated']['src/main.rs'] and
            sha((directory / 'src/host.rs').read_bytes()) == closure['generated']['src/host.rs'] == packet['host_sha256'],
            'self-hosted generated source or host changed')
    observed, ids = Counter(), set()
    marker = re.compile(rb'/\* ral\.proof-native\.v1 module=(\w+) expr=(\d+) line=(\d+) dst_slot=\d+ ops=([1-6,]+) \*/ ')
    for module, expr, line, steps in marker.findall(code):
        require((module, expr) not in ids, 'duplicate self-hosted site')
        ids.add((module, expr))
        observed[module.decode(), int(line), tuple(map(int, steps.split(b',')))] += 1
    require(observed == locations, 'self-hosted site or order drift')
    _, blocks = erase(marker.sub(b'', compare_effects(packet, code)))
    require(blocks == sites, 'self-hosted mutation block differs from seed')


def run(command, cwd, env):
    proc = subprocess.run(command, cwd=cwd, env=env, capture_output=True, timeout=120)
    require(proc.returncode == 0, (proc.stderr or proc.stdout).decode(errors='replace')[-1600:] or 'tool failed')
    return proc.stdout


def observe_memory(work):
    # This fixed probe only includes the verifier's reviewed host. Never build
    # a manifest, source file, or lockfile from the supplied receipt.
    probe = HERE / 'proof_native_memory.rs'
    manifest = work / 'Cargo.toml'
    manifest.write_text('[workspace]\n[package]\nname="memory-probe"\nversion="0.1.0"\nedition="2021"\n'
                        '[dependencies]\nlibc="=0.2.191"\nring="=0.17.14"\n'
                        '[[bin]]\nname="memory-probe"\npath=' + json.dumps(str(probe), ensure_ascii=False) + '\n')
    env = dict(os.environ, CARGO_NET_OFFLINE='true')
    data = run(['cargo', 'run', '--quiet', '--offline', '--target-dir', work / 'target'], work, env)
    observations = work / 'memory.tsv'
    observations.write_bytes(data)
    return observations, dict(probe=sha(probe.read_bytes()), trace=sha(data), count=len(data.splitlines()))


def cursor_profile(packet):
    # Only the reviewed source earns library-specific laws. A module named
    # Cursor from another application may still use ordinary Core contracts.
    pin = '02bfd9e8190888fb0deb32dfb77f92ad022b242145b22f4424c04d60aa24b379'
    if pin not in packet['sources'].values():
        return None
    exports = {f['function']: f['may_write'] for f in packet['functions'] if f['function'].startswith('Cursor.')}
    for fn in ('new', 'contains', 'remaining', 'read', 'advance', 'take'):
        expected = ['cursor.position'] if fn in ('read', 'advance', 'take') else []
        require(exports['Cursor.' + fn] == expected, 'cursor contract drift')
    return pin


def audit_axioms(log, required):
    reports = dict(re.findall(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])", log))
    require(required <= reports.keys(), f'missing axiom reports: {sorted(required - reports.keys())[:3]}')
    axioms = set(' '.join(reports.values()).replace(',', ' ').split())
    require(axioms <= {'Classical.choice', 'propext', 'Quot.sound'}, 'unexpected axiom')
    return sorted(axioms)


def source_snapshot(source, packet):
    # Only use the closure after matching the fresh elaboration. No path in
    # a packet grants IO outside the caller's original Core workspace.
    root = next((p for p in source.parents if (p / 'Cargo.toml').is_file()), None)
    require(root is not None, 'missing Core workspace')
    files = []
    size = 0
    require(0 < len(packet['sources']) <= 128, 'source module count')
    for name, pin in sorted(packet['sources'].items()):
        path = Path(name)
        relative = path.relative_to(root)
        require(path.resolve(strict=True) == path and path.suffix.lower() == '.ral', 'invalid module path')
        with path.open('rb') as stream:
            raw = stream.read((8 << 20) + 1)
        size += len(raw)
        require(len(raw) <= 8 << 20 and size <= 64 << 20 and sha(raw) == pin, 'changed or oversized Core module')
        files.append([str(relative), raw.decode('utf-8')])
    return dict(entry=str(source.relative_to(root)), files=files)


STATIC_PROFILE = 'ral.core.static.v1'
EXECUTION_PROFILE = 'ral.core.execution.v4'
PATCH_PROFILE = 'ral.byte-patch.v1'


def layout_queries(rust):
    # Only the fresh seed output, never a path or a Rust fragment from the
    # receipt. Lean independently checks the inventory against Core syntax.
    types = {'i64': [], 'bool': [], 'host::Buffer<u8>': [], 'host::Process': []}
    owner = None
    for line in rust.splitlines():
        if line.startswith('mod m_'):
            owner = line.split()[1]
        elif line.startswith('pub struct t_'):
            head, contents = line.split(' {', 1)
            fields = []
            for part in contents.removesuffix(',}').removeprefix('pub ').split(',pub '):
                field, ty = part.split(': ', 1)
                fields.append(field)
                types.setdefault(ty, [])
            types[f'crate::{owner}::{head.split()[-1]}'] = fields
        elif line.startswith('#[allow(non_camel_case_types)] pub enum t_'):
            head, contents = line.split(' {', 1)
            types[f'crate::{owner}::{head.split()[-1]}'] = []
            for ty in re.findall(r'c_\w+\(([^()]+)\)', contents):
                types.setdefault(ty, [])
        for ty in re.findall(r'host::seq::<([\w:,<>]+)>\(', line):
            types.setdefault(ty, [])
    require(len(types) <= 8192, 'layout inventory too large')
    return sorted(types.items())


def measure_layout(fresh, work, env, built):
    # Append constant data to a disposable, freshly elaborated crate. Ask
    # rustc for an object, not a layout executable. No user entry is called.
    source = fresh / 'src/main.rs'
    queries = layout_queries(source.read_text(encoding='utf-8'))
    expressions = ['usize::BITS as u64']
    for ty, fields in queries:
        require(re.fullmatch(r'[\w:,<>]+', ty) and all(re.fullmatch(r'f_\w+', f) for f in fields),
                'invalid generated layout query')
        expressions.extend([f'std::mem::size_of::<{ty}>() as u64',
                            f'std::mem::align_of::<{ty}>() as u64'])
        expressions.extend(f'std::mem::offset_of!({ty}, {field}) as u64' for field in fields)
    # A per-plan marker and length locate the packed little-endian constants
    # without interpreting platform-specific object formats or debug data.
    marker = sha256('\n'.join(expressions).encode()).digest()[:16]
    words = [str(n) + 'u64' for n in struct.unpack('<QQ', marker)] + expressions
    with source.open('a', encoding='utf-8') as out:
        out.write(f'\n#[used]\nstatic RAL_LAYOUT: [u64; {len(words)}] = [\n')
        out.writelines(f'({word}).to_le(),\n' for word in words)
        out.write('];\n')
    obj = work / 'layout.o'
    run(['cargo', 'rustc', '--offline', '--quiet', '--manifest-path', fresh / 'Cargo.toml',
         '--target-dir', fresh / 'target', *(['--release'] if built else []),
         '--', '-Cdebuginfo=0', f'--emit=obj={obj}'], work, env)
    data = obj.read_bytes()
    start = data.find(marker)
    require(start >= 0 and data.find(marker, start + 1) < 0 and start + 8 * len(words) <= len(data),
            'missing or ambiguous layout object')
    widths = struct.unpack_from(f'<{len(expressions)}Q', data, start + len(marker))
    require(widths[0] == 64, 'Core physical model requires a 64-bit target')
    rows = []
    pos = 1
    for ty, fields in queries:
        end = pos + 2 + len(fields)
        rows.append([ty, list(widths[pos:end])])
        pos = end
    rustc = run([env.get('RUSTC', 'rustc'), '-vV'], work, env).decode()
    return dict(rows=rows, pointer_bits=widths[0], rustc=rustc, profile='release' if built else 'dev')


def source_model():
    names = ('Syntax', 'Loans', 'LoanVM', 'Lex', 'Parse', 'Events', 'Extraction', 'Names', 'Builtins',
             'Control', 'Arithmetic', 'Access', 'Invocation', 'Layout', 'Allocator', 'Address',
             'Pool', 'Storage', 'Words', 'Image', 'Lifetime', 'Atoms', 'Typing', 'Blocks',
             'RustExpr', 'RustStmt', 'ABI', 'Evaluation', 'Cursor', 'Patch', 'Source')
    return (b'import Lean.Data.Json.FromToJson\nimport Lean.Data.Json.Parser\n' +
            b'\n'.join((HERE / 'Ral' / f'ProofNative{name}.lean').read_bytes() for name in names))


def target_body(code, sources):
    # The preamble can contain only the host declaration and sorted source
    # comments. In particular do not search for a convenient `mod m_` suffix.
    header = 'mod host;\n' + ''.join(
        f'// source {json.dumps(path, ensure_ascii=False)} sha256={pin}\n'
        for path, pin in sorted(sources.items()))
    preamble = header.encode()
    require(code.startswith(preamble), 'target Rust preamble differs')
    return memoryview(code)[len(preamble):]


def check_source(source, packet, raw, code, work, env, model_inputs=(), *, layout=None, fail_growth=None,
                 contract=None):
    # The only generated Lean text is the fixed reference grammar and proof.
    # Both original UTF-8 and seed rows are data, never syntax or import paths.
    model = source_model()
    program = work / 'Source.lean'
    program.write_bytes(model)
    original, candidate = work / 'original.json', work / 'packet.json'
    original.write_text(json.dumps(source_snapshot(source, packet), ensure_ascii=False), encoding='utf-8')
    candidate.write_bytes(raw)
    target = work / 'target.rs'
    body = target_body(code, packet['sources'])
    target.write_bytes(body)
    require(len(model_inputs) <= 32, 'at most 32 model inputs')
    samples = []
    for index, path in enumerate(model_inputs):
        with path.open('rb') as stream:
            data = stream.read((1 << 20) + 1)
        require(len(data) <= 1 << 20, 'model input exceeds 1 MiB')
        sample = work / f'input-{index}'
        sample.write_bytes(data)
        samples.append((sample, sha(data)))
    require(fail_growth is None or (samples and fail_growth > 0),
            '--fail-growth requires a positive allocation number and --model-input')
    abi = work / 'layout.json'
    application = None
    if contract is not None:
        cursor = cursor_profile(packet)
        require(contract == PATCH_PROFILE and cursor is not None and
                len(packet['sources']) == 2 and packet['source_sha256'] != cursor,
                'contract: byte-patch requires the reviewed Cursor library')
        application = dict(profile=contract, theorem='Ral.ProofNative.Source.patch_contract',
                           entry_sha256=packet['source_sha256'], cursor_sha256=cursor,
                           semantics='projected byte pipeline; pinned Cursor laws, sufficient ticks, in-memory IO',
                           scope='all byte lists and modeled growth denials; not universal VM or native equivalence')
    abi.write_text(json.dumps(dict(rows=layout['rows'] if layout else [], fail_growth=fail_growth, contract=contract)))
    log = run(['lean', '--run', str(program), original, candidate, target, abi, *(s for s, _ in samples)],
              work, env).decode()
    # Do not let modeled output or source errors become audit lines.
    audit, marker, tail = log.rpartition('\nmodel runs: ')
    encoded, _, summary = tail.partition('\n')
    require(marker and summary, 'missing Lean model report')
    require(audit.endswith('\napplication: ' + (contract or 'none')), 'missing Lean application verdict')
    runs = json.loads(encoded)
    require(isinstance(runs, list) and len(runs) == len(samples), 'incomplete Lean model report')
    for obs, (_, pin) in zip(runs, samples):
        require(obs['live_blocks'] == 0 and obs['allocations'] == obs['releases'] and
                0 <= obs['exit_releases'] <= obs['releases'] and
                0 <= obs['reuses'] <= obs['allocations'] <= obs['growth_attempts'],
                'unbalanced model lifetime')
        obs['input_sha256'] = pin
        obs['fail_growth'] = fail_growth
    require(layout is not None, 'missing compiler layout evidence')
    layout_pin = sha(json.dumps(layout, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode())
    modules, functions = len(packet['sources']), len(packet['functions'])
    events = sum(len(row['events']) for row in packet['functions'])
    require(summary.rstrip('\n') == f'source execution and target accepted: {modules} {functions} {events} {len(body)}',
            'missing or inconsistent execution or target comparison')
    roots = {'Ral.ProofNative.Source.' + n for n in
             ('lex_scan_complete', 'checkSource_sound', 'checkSource_unique', 'checkDecl_sound', 'child_interval',
              'local_typed', 'call_typed', 'return_typed', 'resolveFn_sound', 'builtinSig_sound', 'loan_disjoint',
              'emitted_execution', 'Control.preservation', 'Control.progress', 'Control.entry_refines',
              'Arithmetic.agreement', 'Access.agreement', 'Access.store_agreement', 'Invocation.agreement',
              'Arithmetic.machine_success_iff', 'Arithmetic.i64_division_success_iff',
              'Arithmetic.i64_remainder_success_iff', 'Access.load_success_bound', 'Access.get_success_bound',
              'Access.store_load_back', 'Access.store_other', 'Access.store_failure_atomic', 'Access.slice_exact',
              'Access.slice_range_failure', 'Access.pop_failure_atomic', 'Access.truncate_failure_atomic',
              'Invocation.machine_steps', 'Invocation.lookup_parameter', 'Invocation.nested_calls',
              'Atomic.read_after_replace', 'Atomic.sibling_preserved',
              'Layout.valid_accepted', 'Layout.record_accepted', 'Layout.variant_accepted',
              'Layout.array_field_in_allocation', 'Layout.nested_array_fields_disjoint', 'Layout.subfield_array_aligned',
              'Allocator.preflight_success', 'Allocator.offer_reserves', 'Allocator.step_failure_atomic',
              'Allocator.trace_safe', 'Physical.store_represents', 'Physical.store_read_sibling',
              'Physical.store_zst_read_updated', 'Physical.disjoint_footprints', 'Physical.spare_unreadable',
              'Physical.stride_aligned', 'Storage.store_agrees',
              'Storage.failure_atomic', 'Storage.relocated', 'Storage.live_inside', 'Storage.growth_preserves_reads',
              'Words.readInt_int', 'Words.readFlag_invalid', 'Words.readText_text', 'Words.readCount_count',
              'Atomic.Image.roundtrip', 'Atomic.Image.unique', 'Atomic.Image.decode_written',
              'Pool.initial_wellFormed', 'Pool.alloc_aligned_bounded', 'Pool.alloc_fresh_generation',
              'Words.readInt_short', 'Pool.alloc_preserves_wellFormed', 'Pool.release_preserves_wellFormed',
              'Pool.live_separate', 'Pool.alloc_reuses', 'Pool.released_handle_stays_dead',
              'Pool.alloc_preserves_live', 'Storage.grow_safe',
              'Pool.release_dead', 'Pool.release_double_free', 'Pool.alloc_old_handle_dead',
              'Atomic.Lifetime.stale_place', 'Atomic.Lifetime.stale_after_reuse', 'Atomic.Lifetime.store_read',
              'Atomic.Lifetime.checkedRead_sound', 'Atomic.Lifetime.sweep_live', 'Atomic.Lifetime.sweep_safe',
              'Atomic.Lifetime.sweep_balance', 'Atomic.Lifetime.protected_live', 'Atomic.Lifetime.finish_empty',
              'BytePatch.all_inputs', 'BytePatch.replacement', 'BytePatch.silent_failure', 'patch_contract',
              'Atomic.activation_restores', 'Atomic.entry_agrees', 'Atomic.execution_agrees',
              'Control.refinement', 'loan_steps_preservation', 'loan_join_contains', 'loan_loop_outer_live', 'owned_safe')}
    return dict(model=sha(model), static_profile=STATIC_PROFILE, execution_profile=EXECUTION_PROFILE,
                target=dict(kind='seed-rust', sha256=sha(code), bytes=len(code), body_bytes=len(body)),
                layout_sha256=layout_pin, layout=layout, application=application,
                modules=modules, functions=functions, events=events,
                axioms=audit_axioms(audit, roots), entry=source.name, model_runs=runs)


def check_lean(schedules, obligations, work, cursor):
    # Only small checked numeric tags enter Lean. The generic theorem quantifies
    # over all disjoint operand effects, so one instantiation covers identical plans.
    models = ['ProofNative', 'ProofNativeContracts', 'ProofNativeMemory', 'ProofNativeBridge',
              'ProofNativeSteps', 'ProofNativeBlocks', 'ProofNativeRefinement']
    roots = ['Memory.transition_failure_atomic', 'Memory.transition_frame', 'Memory.located_relation',
             'Memory.conforms_sound', 'Memory.transition_success_retains_limit', 'Contracts.prefixB_correct',
             'Contracts.body_sound', 'Bridge.primitive_agreement',
             'valid_steps', 'ready_host_dispatch', 'Target.rendered_refines',
             'Memory.conforms_exact', 'Memory.resource_run_relation', 'Memory.resource_failure_atomic',
             'set_index_first', 'set_item_first', 'append_item_first', 'collection_bytes',
             'append_capacity_before_allocation', 'push_byte_before_capacity', 'set_negative_before_range']
    if cursor:
        models.append('ProofNativeCursor')
        roots.extend('Cursor.' + name for name in ('new_bounded', 'remaining_bounded', 'advance_bad', 'take_bad',
            'advance_preserves_bounds', 'advance_preserves_bytes', 'take_preserves_bytes', 'take_exact', 'read_bad',
            'read_exact', 'read_in_bounds', 'read_preserves_bounds', 'read_pair_exact', 'advance_composes'))
    model = b'\n'.join((HERE / 'Ral' / (name + '.lean')).read_bytes() for name in models)
    program = work / 'Replay.lean'
    checks = [f'#print axioms Ral.ProofNative.{root}' for root in roots]
    for i, (op, steps) in enumerate(schedules):
        checks.append(f'theorem schedule{i} : Ral.ProofNative.valid {op} {list(steps)} = true := by decide')
        for claim in ('valid_sound', 'valid_contract', 'valid_length_result', 'valid_exclusive', 'valid_steps'):
            checks.append(f'def {claim}_{i} := Ral.ProofNative.{claim} {op} {list(steps)} schedule{i}')
            checks.append(f'#print axioms {claim}_{i}')
    for i, (kind, inputs) in enumerate(obligations):
        checks.append(f'def valid_{kind}_{i} := Ral.ProofNative.Contracts.{kind}_sound {inputs} (by decide)')
        checks.append(f'#print axioms valid_{kind}_{i}')
    program.write_bytes(model + b'\nset_option maxRecDepth 4096\nset_option maxHeartbeats 2000000\n'
                        + '\n'.join(checks).encode() + b'\n')
    toolchain = (HERE / 'lean-toolchain').read_text().strip()
    env = dict(os.environ, LEAN_PATH=str(work), ELAN_TOOLCHAIN=toolchain)
    observations, memory = observe_memory(work)
    version = run(['lean', '--version'], work, env).decode().strip()
    require(version.startswith('Lean (version ' + toolchain.split(':v')[-1] + ','), 'wrong Lean toolchain')
    log = run(['lean', '--run', str(program), observations], work, env).decode()
    require(memory['count'] > 0 and f"memory native observations accepted: {memory['count']}" in log.splitlines(),
            'missing native observation verdict')
    required = {line.removeprefix('#print axioms ') for line in checks if line.startswith('#print axioms ')}
    return dict(toolchain=toolchain, version=version, model=sha(model), axioms=audit_axioms(log, required),
                distinct_plans=len(schedules),
                contract_checks=obligations.total(), distinct_contract_checks=len(obligations),
                runtime=memory, cursor=cursor)


def certificates(path, packet, witness, proof, per_function):
    # The envelope binds this replay. Per-function keys deliberately exclude
    # unrelated source files but include the transitive callee and model pins.
    context = dict(compiler=packet['compiler_sha256'], host=packet['host_sha256'], checker=sha(Path(__file__).read_bytes()),
                   model=proof['model'], extraction=proof['source']['model'], static_profile=proof['source']['static_profile'],
                   execution_profile=proof['source']['execution_profile'], layout=proof['source']['layout_sha256'],
                   toolchain=proof['toolchain'],
                   lean=proof['version'], probe=proof['runtime']['probe'])
    if proof['source']['application'] is not None:
        context['application'] = proof['source']['application']
    entries = {}
    rules = {}
    for row in packet['functions']:
        name = row['function']
        key = sha(json.dumps([context, row['contract_sha256']], sort_keys=True).encode())
        refs = {}
        for (kind, args), count in per_function[name].items():
            rule = f'{kind}_sound {args}'
            rule_id = sha(rule.encode())
            rules[rule_id] = rule
            refs[rule_id] = count
        entries[name] = dict(id=key, contract=row['contract_sha256'], may_write=row['may_write'], checks=refs,
            requires={e['callee']: e['contract_sha256'] for e in row['events'] if e['kind'] == 'call'})
    data = json.dumps(dict(schema='ral.function-contracts.v2', witness=witness, context=context,
                           functions=entries, rules=rules), sort_keys=True, separators=(',', ':')).encode()
    with path.open('xb') as output:
        output.write(data)
    return sha(data)


def replay(args):
    source = args.source.resolve(strict=True)
    compiler = args.compiler.resolve(strict=True)
    directory = args.build_dir
    raw = (directory / PACKET).read_bytes()
    require(sha(raw) == args.pin, 'wrong witness pin')
    packet = json.loads(raw, object_pairs_hook=unique)
    require(packet['schema'] == 'ral.proof-native.v2', 'expected ral.proof-native.v2; regenerate the receipt')
    require(sha(compiler.read_bytes()) == args.compiler_pin == packet['compiler_sha256'], 'wrong compiler')
    host = HERE.parent / 'src/core/host.rs'
    require(sha(host.read_bytes()) == load(HERE.parent / 'compiler/host-abi.json')['sha256'] == packet['host_sha256'],
            'different reviewed host ABI')
    require(sha(source.read_bytes()) == packet['source_sha256'] == sha((directory / 'source.ral').read_bytes()),
            'wrong original source')
    require(load(directory / 'core-result.json')['passed'] is True and
            load(directory / 'backend-result.json')['passed'] is True, 'failed build')
    operation = load(directory / 'backend-invocation.json')['operation']
    require(operation in ('check', 'build'), 'unknown backend operation')
    built = operation == 'build'
    require(built == (args.artifact is not None) == (packet['artifact_sha256'] is not None), 'wrong artifact scope')
    if built:
        require(sha(args.artifact.read_bytes()) == packet['artifact_sha256'], 'wrong executable')
    require(bool(args.self_hosted) == bool(args.self_pin), 'self-hosted directory and closure pin must be paired')
    sites, schedules, locations = inventory(packet)
    code = (directory / 'src/main.rs').read_bytes()
    require(sha(code) == packet['generated_sha256'] and
            sha((directory / 'src/host.rs').read_bytes()) == packet['host_sha256'], 'changed emitted code')
    erased, blocks = erase(code)
    require(blocks == sites, 'lowered block coverage mismatch')
    if args.self_hosted:
        check_self_hosted(args.self_hosted, args.self_pin, packet, locations, sites)
    obligations, per_function, composition = contracts(packet, args.function)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        env = dict(os.environ, CARGO_NET_OFFLINE='true')
        for mode, flags in [('normal', ['--proof-native']), ('ordinary', [])]:
            if built and mode == 'normal':
                # Build from the original source with the approved producer.
                # Never run the candidate or use a manifest from its receipt.
                binary = work / 'replay'
                run([compiler, 'build', source, '-o', binary, *flags], work, env)
                fresh = work / 'replay.build'
                require(sha(binary.read_bytes()) == packet['artifact_sha256'], 'executable differs from clean rebuild')
            else:
                out = run([compiler, 'check', source, '--format', 'json', '--receipts', work / mode, *flags], work, env)
                result = json.loads(out.splitlines()[-1])
                require(result['status'] == 'accepted', 'replay compiler rejected source')
                fresh = Path(result['receipts'])
            if mode == 'normal':
                regenerated = load(fresh / PACKET)
                layout_crate = fresh
                require(json.dumps(regenerated, sort_keys=True) == json.dumps(packet, sort_keys=True),
                        'typed witness differs from replay')
                expected = load(fresh / 'compiler-closure.json')
                retained = load(directory / 'compiler-closure.json')
                # Paths such as /tmp and /private/tmp may name the same tool.
                # Compare the approved producer bytes; never follow a receipt path.
                expected.pop('producer_executable')
                retained.pop('producer_executable')
                require(expected == retained and load(directory / 'core-source-closure.json') == packet['sources'],
                        'compiler closure changed')
            else:
                require((fresh / 'src/main.rs').read_bytes() == erased, 'erasure differs from ordinary lowering')
        layout = measure_layout(layout_crate, work, env, built)
        extraction = check_source(source, packet, raw, code, work, dict(env, LEAN_PATH=str(work),
                                  ELAN_TOOLCHAIN=(HERE / 'lean-toolchain').read_text().strip()), args.model_input,
                                  layout=layout, fail_growth=args.fail_growth, contract=args.require_contract)
        proof = check_lean(schedules, obligations, work, cursor_profile(packet))
        proof['source'] = extraction
    if args.certificates:
        composition['certificates_sha256'] = certificates(args.certificates, packet, args.pin, proof, per_function)
    return dict(status='checked', schema=packet['schema'], witness=args.pin, functions=len(packet['functions']),
                rebuilt_sha256=packet['artifact_sha256'] if built else None,
                sites=sites.total(), contracts=composition,
                operations={op: sum(n for (name, _), n in sites.items() if op == name) for op in OPS},
                erasure='exact', self_hosted_site_agreement=args.self_pin, lean=proof,
                scope='Core execution with measured ABI, portable slot images and generation-checked pool reuse. '
                      'Model runs are observations; Rust encoding, drop timing, OS allocation, IO and toolchain remain trusted.')


def configure(parser):
    parser.add_argument('source', type=Path)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument('--build-dir', type=Path)
    parser.add_argument('--pin', required=True, help='reviewed proofs/proof-native.json SHA-256')
    parser.add_argument('--compiler', type=Path, required=True)
    parser.add_argument('--compiler-pin', required=True)
    parser.add_argument('--artifact', type=Path)
    parser.add_argument('--require-contract', choices=[PATCH_PROFILE],
                        help='require an application theorem in addition to the Core execution profile')
    parser.add_argument('--fail-growth', type=int, metavar='N',
                        help='deny the Nth required buffer growth in each model run (one-based); never inject native OOM')
    parser.add_argument('--model-input', type=Path, action='append', default=[], metavar='FILE',
                        help='run Core main in Lean with these stdin bytes; repeat for independent inputs, no native execution')
    parser.add_argument('--certificates', type=Path, help='write checked function dependencies and reusable rule IDs to a fresh file')
    parser.add_argument('--function', action='append', default=[], metavar='MODULE.FN',
                        help='show this contract, its consumers and operand frames; still verifies the complete closure')
    parser.add_argument('--self-hosted', type=Path, help='optional self-hosted Core receipt directory')
    parser.add_argument('--self-pin', help='reviewed self-hosted compiler-closure.json SHA-256')
    return inputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    configure(parser)
    try:
        print(json.dumps(replay(parser.parse_args())))
        return 0
    except (ValueError, KeyError, TypeError, IndexError, OSError, AttributeError, RecursionError, subprocess.SubprocessError) as error:
        print(json.dumps(dict(status='rejected', error=str(error))))
        return 1


if __name__ == '__main__':
    sys.exit(main())
