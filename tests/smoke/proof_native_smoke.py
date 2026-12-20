"""Exercise both native lowerings and the receipt verifier, not just generated text."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CASE = '''module Order;
// Phantom calls in comments and strings must not move any argument boundary.
fn index(mode:Int)->Int {
    write("I");
    if mode == 2 {return fail[Int]("index failed");}
    if mode == 3 || mode == 4 {return -1;}
    return 0;
}
fn item(mode:Int)->Int {
    write("V");
    if mode == 1 || mode == 4 {return fail[Int]("item failed");}
    if mode == 5 {return 256;}
    return 77;
}
pub fn main()->Int {
    let decoy:Bytes="pop[Int](xs) // item(mode) set_at[Int](&mut xs,0,1)";
    let input:Bytes=read(1);
    let mode:Int=get(input,0);
    let xs:Seq[Int]=seq[Int](1);
    let ys:Seq[Int]=seq[Int](1);
    let data:Bytes=bytes(0);
    if !(mode >= 2 || mode < 0) {
        append_to[Int](&mut xs,0);
        return append_to[Int](&mut xs,item(mode));
    }
    if mode < 5 {return set_at[Int](&mut xs,index(mode),item(mode));}
    if mode < 7 {return push_to(&mut data,item(mode));}
    if mode == 7 {return set_at[Int](&mut xs,index(mode),item(mode));}
    append_to[Int](&mut xs,append_to[Int](&mut ys,item(mode)));
    return at(xs,0) + at(ys,0) - 78;
}
'''


def pin(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def run(*command, code=0, data=b''):
    # The verifier runs two seed checks, a trusted probe build and Lean, each
    # with its own deadline. A single-build deadline mustn't cut off the chain.
    deadline = 5 * 120 if command[0] == sys.executable else 120
    proc = subprocess.run(command, input=data, capture_output=True, timeout=deadline)
    if proc.returncode != code:
        raise AssertionError((command, proc.returncode, proc.stdout[-2000:], proc.stderr[-2000:]))
    return proc


def source_controls(source, raw, code):
    # Test the Lean consumer directly: a rejection by the outer digest check
    # or by recompiling the source with the same producer would prove nothing.
    sys.path.insert(0, str(ROOT / 'proofs'))
    from check_proof_native import check_source
    for change in ('omitted', 'reordered', 'target', 'interval', 'empty-body', 'signature'):
        packet = json.loads(raw)
        rows = {r['function']: r for r in packet['functions']}
        events = rows['Order.main']['events']
        write = next(e for e in events if e.get('op') == 'set_at')
        if change == 'omitted':
            events.pop()
        elif change == 'reordered':
            i = events.index(write)
            events[i-1], events[i-2] = events[i-2], events[i-1]
        elif change == 'target':
            write['target'] = 'ys'
        elif change == 'interval':
            write['item_events'][0] = write['index_events'][0]
        elif change == 'empty-body':
            packet['functions'].remove(rows['Order.index'])
        else:
            rows['Order.index']['parameters'][0]['access'] = 'move'
        with tempfile.TemporaryDirectory() as tmp:
            try:
                check_source(source, packet, json.dumps(packet).encode(), code, Path(tmp),
                             dict(os.environ, LEAN_PATH=tmp, ELAN_TOOLCHAIN=(ROOT / 'proofs/lean-toolchain').read_text().strip()))
            except ValueError as exc:
                assert 'source extraction rejected:' in str(exc) and 'Order.' in str(exc), exc
            else:
                raise AssertionError('accepted changed source projection: ' + change)
    print('Lean independently refused six altered event streams or signatures')
    # Keep every packet field (including event order) and source file fixed.
    # This calls Lean directly; rejection by the outer code hash is insufficient.
    packet = json.loads(raw)
    for before, after in ((b'77i64', b'78i64'), (b'host::sub(', b'host::add('),
                          (b'__pn_dst, __pn_index, __pn_item', b'__pn_dst, __pn_item, __pn_index'),
                          (b'host::tick()?; ', b''), (b'fn main() {', b'fn main() { return;')):
        assert before in code, before
        with tempfile.TemporaryDirectory() as tmp:
            try:
                check_source(source, packet, raw, code.replace(before, after, 1), Path(tmp),
                             dict(os.environ, LEAN_PATH=tmp, ELAN_TOOLCHAIN=(ROOT / 'proofs/lean-toolchain').read_text().strip()))
            except ValueError as exc:
                assert 'target Rust differs at byte' in str(exc), exc
            else:
                raise AssertionError('accepted changed native target: ' + repr(before))
    print('Lean independently refused five event-preserving target substitutions')


def static_controls():
    # Keep the packet fixed and exercise the real front end without Rust or
    # source pins. Only a static rejection counts, not a syntax/coverage error.
    from check_proof_native import source_model
    pair = 'record Pair { left:Bytes; right:Bytes; } '
    init = 'let p:Pair=Pair{left:"L",right:"R"}; '
    move = 'let x:Bytes=p.left; '
    cases = []

    def case(body, *, extra='', deps=(), expect='static:'):
        files = [['M.ral', 'module M; ' + extra + ' pub fn main()->Int {' + body + '}'], *deps]
        cases.append((json.dumps(dict(entry='M.ral', files=files)), expect))

    case('return true;', expect='expected return Int')
    case('return true+1;', expect='invalid operands')
    case('if 1 {return 1;} return 0;', expect='condition requires Bool')
    case('return f(false);', extra='fn f(a:Int)->Int{return a;}', expect='argument types')
    case('let xs:Seq[Int]=seq[Int](1); return append_to[Int](&mut xs,false);', expect='argument types')
    case('let x:Int=x; return x;', expect='unbound local')
    case('if true {let x:Int=1;} return x;', expect='unbound local')
    case('if true {let x:Int=1;} let x:Int=2; return x;', expect='')
    case('let x:Int=1; let x:Int=2; return x;', expect='duplicate local')
    case('return 0;', extra='fn unused()->Int{return false;}', expect='M.unused:')
    case('return 0;', extra='fn f()->Int{return 1;} fn f()->Int{return 2;}')
    case('return 0;', extra='fn bad(p:&Pair)->Bytes{return p.left;} ' + pair, expect='cannot move borrowed')
    case('let p:Pair=Pair{left:"",left:""}; return 0;', extra=pair, expect='duplicate field')
    case('match some[Int](1) {Option.Some(n)=>{return n;}}', expect='non-exhaustive')
    case('match some[Int](1) {Option.Some(n)=>{return n;} Option.None=>{return 0;}}', expect='')
    case('return Lib.f();', extra='import "lib.ral";', deps=[['lib.ral','module Lib; fn f()->Int{return 1;}']])
    public = ['lib.ral','module Lib; pub fn f()->Int{return 1;}']
    case('return Lib.f();', extra='import "mid.ral";', deps=[['mid.ral','module Mid; import "lib.ral";'],public])
    case('return Lib.f();', extra='import "lib.ral";', deps=[public], expect='')
    case(init + move + 'return length(p.left);', extra=pair)
    case(init + move + 'return length(p.right);', extra=pair, expect='')
    case(init + 'if true {' + move + '} return length(p.left);', extra=pair)
    case(init + 'if true {' + move + 'return 0;} return length(p.left);', extra=pair, expect='')
    case(init + 'for i in 0..2 {' + move + '} return 0;', extra=pair)
    case(init + 'loop 2 {' + move + 'break;} return 0;', extra=pair)
    case('let a:Bytes=""; let b:Bytes=a; a=""; return length(a);', expect='')
    case('let a:Bytes=""; return push_to(&mut a,length(a));')
    case('let p:Point=Point{x:0}; return f(&mut p,p.x);',
         extra='record Point{x:Int;} fn f(p:&mut Point,x:Int)->Int{return x;}')
    case('let a:Bytes=""; return push_to(a,1);', expect='explicit &mut')
    case('let a:Bytes=""; return push_to(&mut a,1);', expect='')
    shared = 'fn size(a:&Bytes)->Int{return length(a);}'
    case('return size("abc");', extra=shared, expect='')
    case('return size(&"abc");', extra=shared, expect='')
    case('let a:Bytes="abc"; return size(&a);', extra=shared, expect='')
    case('let a:Bytes="abc"; return size(a);', extra=shared, expect='explicit & required')
    case('return size(bytes(2));', extra=shared, expect='explicit & required')
    case('return size(&mut "abc");', extra=shared, expect='borrow mode mismatch')
    case('return size("abc");', extra='fn size(a:&mut Bytes)->Int{return length(a);}', expect='explicit &mut')
    case('let xs:Seq[Bytes]=seq[Bytes](2); return f(&at(xs,0),&mut xs);',
         extra='fn f(x:&Bytes,y:&mut Seq[Bytes])->Int{return length(x);}')
    case('let xs:Seq[Bytes]=seq[Bytes](2); let a:Bytes=at(xs,0); return 0;', expect='cannot move borrowed')
    case('let xs:Seq[Int]=seq[Int](2); return at(xs,0);', expect='')
    case('if true {return 0;}')
    case('break;')
    case('return 0; return 1;')
    with tempfile.TemporaryDirectory() as name:
        work = Path(name)
        (work / 'cases.json').write_text(json.dumps(cases))
        program = work / 'Controls.lean'
        program.write_bytes(source_model() + r'''
open Ral.ProofNative.Source
#eval show IO Unit from do
  let raw <- IO.FS.readFile "cases.json"
  let tests : List (String × String) ← IO.ofExcept (Lean.Json.parse raw >>= Lean.fromJson?)
  for (input, expected) in tests do
    let .error msg := checkInput input "{\"functions\":[]}" "" | throw (IO.userError "empty packet passed")
    let ok := if expected.isEmpty then msg == "source function coverage mismatch"
              else msg.startsWith "static:" && msg.contains expected
    unless ok do throw (IO.userError s!"{input}: expected {expected}, got {msg}")
  IO.println s!"static controls passed: {tests.length}"

namespace Ral.ProofNative.Source.Control
-- A finite input stream of loop bounds, predicates and return literals.
-- The output retains ticks and executed return values on both exit paths.
private def controlHost : Host Int (List Int)
  | .tick, w => (.ok (), 0 :: w)
  | .enterScope, w => (.ok (), w)
  | .leaveScope, w => (.ok (), w)
  | .index _ i, w => (.ok (), (100 + i : Nat) :: w)
  | .test (.atom "Bool" b), w => (.ok (b == "true"), w)
  | .count (.atom "Int" n), w => (.ok (n.toNat?.getD 0), w)
  | .result (.atom "Int" n), w => (.ok (n.toInt?.getD 0), w)
  | .statement (.discard (.atom "Int" n)), w => (.ok (), (n.toInt?.getD 0) :: w)
  | .statement (.discard (.call "fail" _ _ _)), w => (.error "failed", -1 :: w)
  | _, w => (.error "unexpected request", w)

private def runControl (body : Tree) : Except String Int × List Int :=
  match entry Int body with
  | .error msg => (.error msg, [])
  | .ok code =>
    match eval controlHost code.val [] with
    | (.ok (.returned v), w) => (.ok v, w.reverse)
    | (.error msg, w) => (.error msg, w.reverse)
    | (_, w) => (.error "escaped jump", w.reverse)

#eval show IO Unit from do
  let ret := Tree.ret (.atom "Int" "7")
  let put := Tree.discard (.atom "Int" "23")
  let failNow := Tree.discard (.call "fail" 1 ["Int"] [.atom "Bytes" "failed"])
  let bound := Tree.atom "Int" "2"
  let times := fun t => Tree.bounded (some "i") bound t
  let run := fun t => runControl (.block [t,ret])
  let (.ok 7, [0,0,100,23,0,101,23]) := run (times (.block [put,.jump "continue"]))
    | throw (IO.userError "wrong back edge")
  let (.ok 7, [0,0]) := run (.bounded none bound (.jump "break"))
    | throw (IO.userError "break failed to suppress exhaustion")
  let (.error "resource: loop iteration limit exhausted", [0,0,23,0,23]) := run (.bounded none bound put)
    | throw (IO.userError "missing exhaustion")
  let (.error "failed", [0,0,100,23,-1]) := run (times (.block [put,failNow,put]))
    | throw (IO.userError "first error or effect prefix lost")
  let (.ok 7, [0,0,100]) := run (times (.cond (.atom "Bool" "true") ret failNow))
    | throw (IO.userError "unselected branch or second iteration ran")
  IO.println "control VM: branches, jumps, error prefixes and exhaustion passed"
end Ral.ProofNative.Source.Control

open Ral.ProofNative.Source.Atomic
#eval show IO Unit from do
  let w : World := {arena := {failGrowth := some 1}}
  let go := Atomic.expr machine [] "M" (fun _ _ => throw "unexpected call") 4
  for t in [Tree.atom "Bytes" "abc", .borrow false (.atom "Bytes" "abc")] do
    let .ok (.bytes b xs) after := actual go "shared" t w | throw (IO.userError "literal loan failed")
    unless xs == "abc".toUTF8 && b.generation == 0 && after.arena.attempts == 0 do
      throw (IO.userError "shared literal allocated")
  let .error "resource: allocation failed" _ := actual go "move" (.atom "Bytes" "abc") w
    | throw (IO.userError "owned literal bypassed growth denial")
  unless Words.int (-9223372036854775808) == [0,0,0,0,0,0,0,128] &&
         Words.int (-2) == [254,255,255,255,255,255,255,255] &&
         Words.int 9223372036854775807 == [255,255,255,255,255,255,255,127] do
    throw (IO.userError "signed little-endian bytes")
  let text := "λ" ++ String.singleton (Char.ofNat 0) ++ String.singleton (Char.ofNat 0x044E)
  let some (name,[42]) := Words.readText (Words.text text ++ [42]) | throw (IO.userError "UTF8 frame")
  unless name == text do throw (IO.userError "embedded NUL lost")
  for bs in [[1,2], [1,1,0], [0,0], [5,1,255], [99], [4,1]] do
    unless (Image.decode bs).isNone do throw (IO.userError "malformed image")
  unless (Lifetime.checkedRead (.int 4) (0 :: Words.int 5)).isNone do throw (IO.userError "changed bytes")
  let some (k,p) := Pool.alloc {} 16 8 | throw (IO.userError "allocate")
  let some t := Pool.release p k | throw (IO.userError "free")
  unless (Pool.release t k).isNone do throw (IO.userError "double free")
  let some (next,u) := Pool.alloc t 16 8 | throw (IO.userError "reuse")
  let w : World := {arena := {pool := u}, images := [(k,#[[0]]),(next,#[[1]])], cells := #[(2,.int 5)]}
  let old : Storage.Buffer := ⟨2,⟨8,8⟩,2,k.base,k.generation⟩
  unless k.base == next.base && k.generation != next.generation && u.next == p.next &&
      (Lifetime.slots w old).isNone && (Lifetime.slots w {old with generation := next.generation}) == some #[[1]] &&
      (Pool.release u k).isNone && (Lifetime.deref w ⟨0,1,[]⟩).isNone do
    throw (IO.userError "old generation revived")
  unless (Pool.alloc t (2^64) 8).isNone do throw (IO.userError "address wrap")
  IO.println "image and generation controls passed"
'''.encode())
        p = subprocess.run(['lean', program], cwd=work, capture_output=True, timeout=120,
                           env=dict(os.environ, LEAN_PATH=name, ELAN_TOOLCHAIN=(ROOT / 'proofs/lean-toolchain').read_text().strip()))
        assert p.returncode == 0 and f'static controls passed: {len(cases)}'.encode() in p.stdout, (p.stdout, p.stderr)
        assert b'control VM: branches, jumps, error prefixes and exhaustion passed' in p.stdout
        assert b'image and generation controls passed' in p.stdout
    print(f'{len(cases)} independent static controls passed; 5 control VM paths passed')


def model_inputs(root, cases):
    flags = []
    for i, data in enumerate(cases):
        sample = root / f'stdin-{i}'
        sample.write_bytes(data)
        flags.extend(['--model-input', sample])
    return flags


def compare_model(result, samples, native):
    runs = result['lean']['source']['model_runs']
    for data, obs, proc in zip(samples, runs, native, strict=True):
        assert obs['input_sha256'] == hashlib.sha256(data).hexdigest()
        assert bytes(obs['stdout']) == proc.stdout, (data, obs, proc.stdout)
        assert obs['live_blocks'] == 0 and obs['allocations'] == obs['releases'], obs
        if proc.stderr:
            assert obs['result'] is None and (obs['error'] + '\n').encode() == proc.stderr, (data, obs, proc.stderr)
        else:
            assert obs['error'] is None and obs['result'] == proc.returncode, (data, obs, proc.returncode)
    return runs


def atomic_cases(root, compiler, check):
    source = root / 'Arithmetic.ral'
    source.write_text('''module Arithmetic;
record Pair { first:Int; last:Int; }
variant Kind { Single(Int), Both(Pair) }
record Row { flag:Bool; kind:Kind; position:Pair; }
fn grow_rows()->Int {
    let rows:Seq[Row]=seq[Row](5);
    for i in 0..5 {
        write("R");
        append_to[Row](&mut rows,Row{flag:true,kind:Kind.Single(i),position:Pair{first:i,last:i+1}});
    }
    write("D");
    return at(rows,0).position.last + at(rows,4).position.first;
}
fn make_bytes(x:Int)->Bytes {
    if x>=0 {
        let data:Bytes=bytes(1);
        push_to(&mut data,x);
        return data;
    }
    return bytes(0);
}
fn lifetime(bad:Bool)->Int {
    for i in 0..4 {
        let data:Bytes=make_bytes(65+i);
        write(data);
    }
    let items:Seq[Bytes]=seq[Bytes](2);
    append_to[Bytes](&mut items,make_bytes(70));
    append_to[Bytes](&mut items,make_bytes(71));
    set_at[Bytes](&mut items,0,make_bytes(72));
    let held:Bytes=pop[Bytes](&mut items);
    truncate[Bytes](&mut items,0);
    append_to[Bytes](&mut items,make_bytes(73));
    write(at(items,0));
    if bad {return get(at(items,1),0);}
    return get(held,0);
}
fn mark(x:Int)->Int { write("M"); return x; }
fn pair(x:Int,y:Int)->Int { write("P"); return x+y; }
fn compute(n:Int,lo:Int,hi:Int)->Int {
    if n==0 {return hi + 1;}
    if n==1 {return lo - 1;}
    if n==2 {return hi * 2;}
    if n==3 {return -lo;}
    if n==4 {return lo / -1;}
    if n==5 {return lo % -1;}
    if n==6 {return hi / 0;}
    if n==7 {return hi % 0;}
    if n==8 {return pair(mark(-7 / 3),mark(-7 % 3)) + 3;}
    if n==9 {return pair(mark(1), hi + 1);}
    if n==10 {return pair(lo - 1, mark(2));}
    if n==11 {if false && mark(1)==1 || true || mark(2)==2 {return 8;} return 9;}
    if n==12 {return get("AB",-1);}
    if n==13 {return get("AB",2);}
    if n==14 {return get(slice("ABC",1,2,2),1);}
    if n==15 {return arg_count();}
    if n==17 {return grow_rows();}
    if n==18 {return length(seq[Pair](4194304));}
    if n==19 {return length(seq[Pair](4194305));}
    if n==20 || n==21 {return lifetime(n==21);}
    let xs:Seq[Int]=seq[Int](2);
    append_to[Int](&mut xs,41);
    append_to[Int](&mut xs,1);
    set_at[Int](&mut xs,1,2);
    return at(xs,0)+at(xs,1);
}
pub fn main()->Int { return compute(get(read(1),0),-9223372036854775808,9223372036854775807); }
''')
    app = root / 'arithmetic'
    run(compiler, 'build', source, '-o', app, '--proof-native')
    receipt = root / 'arithmetic.build'
    raw = (receipt / 'proofs/proof-native.json').read_bytes()
    codes = [1]*8 + [0, 1, 1, 8, 1, 1, 67, 43, 5, 0, 1, 71, 1]
    samples = [bytes([i]) for i in [*range(15), *range(16, 22)]]
    native = [run(app, data=data, code=code) for data, code in zip(samples, codes, strict=True)]
    result = json.loads(run(*check, source, '--build-dir', receipt, '--pin', hashlib.sha256(raw).hexdigest(),
                            '--artifact', app, *model_inputs(root, samples)).stdout)
    observed = compare_model(result, samples, native)
    assert [bytes(x['stdout']) for x in observed[8:12]] == [b'MMP', b'M', b'', b'']
    assert [x['calls'] for x in observed[8:12]] == [5, 3, 2, 2]
    assert (observed[15]['loads'], observed[15]['stores']) == (3, 1)
    assert (observed[16]['growth_attempts'], observed[16]['relocations']) == (3, 1)
    assert observed[18]['error'] == 'resource: sequence exceeds byte capacity'
    for obs in observed[19:]:
        assert bytes(obs['stdout']) == b'ABCDI' and obs['reuses'] >= 4, obs
        assert obs['releases'] - obs['exit_releases'] >= 4, obs
        assert obs['encoded_bytes'] > obs['decoded_bytes'] > 0, obs
    assert observed[20]['error'] == 'bounds: index out of range'
    layout = result['lean']['source']['layout']
    assert dict(layout['rows'])['crate::m_Arithmetic::t_Pair'][:2] == [16, 8]
    from check_proof_native import check_source
    def model(table, modes, deny=None):
        with tempfile.TemporaryDirectory() as tmp:
            return check_source(source, json.loads(raw), raw, (receipt / 'src/main.rs').read_bytes(), Path(tmp),
                                dict(os.environ, LEAN_PATH=tmp, ELAN_TOOLCHAIN=(ROOT / 'proofs/lean-toolchain').read_text().strip()),
                                model_inputs(root, [bytes([i]) for i in modes])[1::2],
                                layout=table, fail_growth=deny)['model_runs']
    # stdin and initial reserve succeeded. Spare capacity must not consume
    # another grant. Attempt three is the first relocation, after five writes.
    failed, spare, guard = model(layout, [17, 16, 19], 3)
    assert (failed['error'], bytes(failed['stdout']), failed['relocations']) == (
        'resource: allocation failed', b'RRRRR', 0), failed
    assert (failed['allocations'], failed['releases'], failed['live_blocks']) == (2, 2, 0)
    assert (spare['result'], spare['growth_attempts']) == (43, 2)
    assert (guard['error'], guard['growth_attempts']) == (observed[18]['error'], 1)
    overlap = json.loads(json.dumps(layout))
    pair = dict(overlap['rows'])['crate::m_Arithmetic::t_Pair']
    pair[-1] = pair[-2]
    for table, reason in [(layout, 'model: unsupported builtin arg_count'), (overlap, 'layout: invalid record'),
                          (dict(layout, rows=layout['rows'][:-1]), 'layout: incomplete')]:
        try:
            model(table, [15])
        except ValueError as exc:
            assert reason in str(exc), exc
        else:
            raise AssertionError('unexpected model acceptance: ' + reason)
    print('21 model paths matched native; byte images, lifetimes, reuse, growth failure and ABI drift checked')


def exercise(root, compiler, driver):
    example = ROOT / 'examples/ProofNative.ral'
    app = root / 'patch'
    run(compiler, 'build', example, '-o', app, '--proof-native')
    samples = [b'A\x00Z', b'A\x01Z', b'A\x00', b'', b'A', b'A\xff', b'A\xffZ',
               b'\xff\x00\x00', b'\x00\x00\xff', b'A\x00ZX']
    native = [run(app, data=data, code=int(i not in (0, 7, 8))) for i, data in enumerate(samples)]
    assert native[0].stdout == b'Z'
    assert b'index out of range' in native[1].stderr
    assert b'cursor exhausted' in native[2].stderr
    assert b'cursor exhausted' in native[5].stderr and not native[5].stdout
    assert native[7].stdout == b'\x00' and native[8].stdout == b'\xff'
    assert b'input too large' in native[9].stderr and not native[9].stdout
    check = [sys.executable, ROOT / 'proofs/check_proof_native.py', '--compiler', compiler, '--compiler-pin', pin(compiler)]
    patch_dir = root / 'patch.build'
    packet = patch_dir / 'proofs/proof-native.json'
    result = json.loads(run(*check, example, '--build-dir', patch_dir, '--pin', pin(packet), '--artifact', app,
                            '--function', 'ProofNative.patch', '--function', 'Cursor.read',
                            '--require-contract', 'ral.byte-patch.v1', *model_inputs(root, samples)).stdout)
    runs = compare_model(result, samples, native)
    assert [r['stores'] for r in runs] == [1, 0, 0, 0, 0, 0, 0, 1, 1, 0]
    assert [r['loads'] for r in runs] == [4, 3, 2, 0, 1, 2, 3, 4, 4, 0]
    claim = result['lean']['source']['application']
    assert claim['profile'] == 'ral.byte-patch.v1' and claim['entry_sha256'] == pin(example)
    assert claim['cursor_sha256'] == pin(ROOT / 'stdlib/cursor.ral')
    selected = result['contracts']['selected']
    assert result['lean']['cursor'] == pin(ROOT / 'stdlib/cursor.ral')
    assert selected['ProofNative.patch']['may_write'] == ['cursor.position', 'out.data']
    assert len(selected['Cursor.read']['consumers']) == 3
    frame = selected['ProofNative.patch']['frames'][1]
    assert frame['index_writes'] == frame['item_writes'] == ['cursor.position']
    assert frame['failure_preserves'] == 'out.data'
    assert frame['checks_after_operands'] == ['tick', 'nonnegative', 'index_lt_length']
    print('Cursor: one contract, three reads, retained input position on failed set')
    source = root / 'Order.ral'
    source.write_text(CASE)
    plain = root / 'plain'
    ordered = root / 'ordered'
    run(compiler, 'build', source, '-o', plain)
    run(compiler, 'build', source, '-o', ordered, '--proof-native')
    args = []
    binaries = [plain, ordered]
    if driver:
        (root / 'src/core').mkdir(parents=True)
        (root / 'src/core/host.rs').write_bytes((ROOT / 'src/core/host.rs').read_bytes())
        os.environ.update(RAL_CORE_SOURCE_ROOT=str(root), RAL_CORE_OUTPUT_ROOT=str(root), RAL_CORE_TOOLS='cargo')
        run(driver, 'build', 'Order.ral', '-o', 'second', '--proof-native')
        binaries.append(root / 'second')
        second = root / 'second.build'
        args = ['--self-hosted', second, '--self-pin', pin(second / 'compiler-closure.json')]
    cases = [(b'V', b'sequence capacity exhausted'), (b'V', b'item failed'), (b'I', b'index failed'),
             (b'IV', b'negative index'), (b'IV', b'item failed'), (b'V', b'byte outside 0..255'),
             (b'V', b'byte builder capacity exhausted'), (b'IV', b'index out of range'), (b'V', b'')]
    samples = [bytes([i]) for i in range(len(cases))]
    native = []
    for i, (output, error) in enumerate(cases):
        outcomes = set()
        for binary in binaries:
            proc = run(binary, data=bytes([i]), code=int(bool(error)))
            assert proc.stdout == output and error in proc.stderr, (binary, i, proc.stdout, proc.stderr)
            outcomes.add((proc.stdout, proc.stderr))
        assert len(outcomes) == 1, (i, outcomes)
        native.append(proc)
    print(len(binaries), 'backends, 9 exact outcomes including nested mutation')
    receipt = root / 'ordered.build'
    witness = receipt / 'proofs/proof-native.json'
    def replay(code=0, artifact=ordered, compare=True, inputs=()):
        return json.loads(run(*check, source, '--build-dir', receipt, '--pin', pin(witness), '--artifact',
                              artifact, *(args if compare else []), *inputs, code=code).stdout)
    result = replay(inputs=model_inputs(root, samples))
    compare_model(result, samples, native)
    assert result['operations'] == {'append_to': 4, 'push_to': 1, 'set_at': 2}
    print(result)
    assert result['rebuilt_sha256'] == pin(ordered)
    assert 'executable' in replay(1, plain)['error']
    original = witness.read_bytes()
    # A self-consistent re-pinned packet plus an unrelated real executable
    # must not pass a check-only replay that copied the claimed hash.
    forged = json.loads(original)
    forged['artifact_sha256'] = pin(app)
    witness.write_text(json.dumps(forged))
    assert 'clean rebuild' in replay(1, app, compare=False)['error']
    witness.write_bytes(original)
    code = (receipt / 'src/main.rs').read_bytes()
    assert result['lean']['source']['target']['sha256'] == hashlib.sha256(code).hexdigest()
    source_controls(source, original, code)
    static_controls()
    for change in ['order', 'missing', 'call']:
        doc = json.loads(original)
        events = next(f['events'] for f in doc['functions'] if f['function'] == 'Order.main')
        if change == 'missing':
            del events[max(i for i, e in enumerate(events) if e['kind'] == 'mutation'):]
        elif change == 'order':
            next(e for e in events if e.get('op') == 'set_at')['steps'] = [1, 3, 2, 5]
        else:
            next(e for e in events if e.get('callee') == 'Order.index')['callee'] = 'Order.item'
        witness.write_text(json.dumps(doc))
        if driver and change == 'order':
            assert 'self-hosted site or order drift' in replay(1)['error']
        reason = replay(1, compare=False)['error']
        expected = {'missing': 'coverage', 'call': 'stale contract', 'order': 'contract digest mismatch'}
        assert expected[change] in reason, (change, reason)
    witness.write_bytes(original)
    source.write_text(CASE + '\n')
    assert 'source' in replay(1)['error']
    for failed in [ROOT / 'examples/rejected/ownership/MutationAlias.ral', ROOT / 'examples/hello-world.ral']:
        run(compiler, 'check', failed, '--proof-native', '--receipts', root / 'errors', code=1)
    assert not list((root / 'errors').rglob('proof-native.json'))
    run(compiler, 'check', example, '--proof-native', '--no-receipts', code=1)
    print('Rejected changed artifact, reordered steps, missing site, substituted call, changed source, alias and unsupported modes')
    if driver:
        alias = ROOT / 'examples/rejected/ownership/MutationAlias.ral'
        (root / alias.name).write_bytes(alias.read_bytes())
        refused = run(driver, 'check', alias.name, '--proof-native', code=1)
        assert b'E0499' in refused.stderr, refused.stderr
    effects(root, compiler, driver, check)
    atomic_cases(root, compiler, check)


def effects(root, compiler, driver, check):
    source = root / 'Effects.ral'
    text = '''module Effects;
record Head { value:Int; }
record State { head:Head; items:Seq[Int]; bytes:Bytes; }
fn change(x:&mut Head)->Int { x.value=x.value+1; return x.value; }
fn combine(x:&mut Head, ys:&mut Seq[Int])->Int {
    append_to[Int](ys,change(x));
    return pop[Int](ys);
}
fn fill(s:&mut State)->Int {
    append_bytes_to(&mut s.bytes,\"X\",0,1);
    truncate[Int](&mut s.items,0);
    return combine(&mut s.head,&mut s.items);
}
fn same(a:&Bytes,b:&Bytes)->Bool {return equal(a,b);}
pub fn main()->Int {
    let v:State=State{head:Head{value:0},items:seq[Int](1),bytes:bytes(1)};
    let n:Int=fill(&mut v);
    if !same(&v.bytes,&v.bytes) || n!=v.head.value || length(v.items)!=0 {return 1;}
    write(&v.bytes);
    return 0;
}
'''
    source.write_text(text)
    app = root / 'effects'
    run(compiler, 'build', source, '-o', app, '--proof-native')
    native = run(app)
    assert native.stdout == b'X'
    receipt = root / 'effects.build'
    packet = receipt / 'proofs/proof-native.json'
    certs = root / 'contracts.json'
    optional = []
    if driver:
        run(driver, 'build', source.name, '-o', 'effects2', '--proof-native')
        assert run(root / 'effects2').stdout == b'X'
        second = root / 'effects2.build'
        optional = ['--self-hosted', second, '--self-pin', pin(second / 'compiler-closure.json')]
    def verify(*flags, code=0):
        return json.loads(run(*check, source, '--build-dir', receipt, '--artifact', app, '--pin', pin(packet),
                              *flags, code=code).stdout)

    result = verify('--certificates', certs, *optional, *model_inputs(root, [b'']))
    compare_model(result, [b''], [native])
    assert pin(certs) == result['contracts']['certificates_sha256']
    functions = json.loads(certs.read_bytes())['functions']
    assert functions['Effects.fill']['may_write'] == ['s.bytes', 's.head.value', 's.items']
    assert functions['Effects.main']['may_write'] == []
    assert functions['Effects.fill']['requires']['Effects.combine'] == functions['Effects.combine']['contract']
    original = packet.read_bytes()
    for change, reason in [('omitted', 'write summary'), ('wrong-type', 'call contract mismatch'),
                           ('alias', 'overlapping argument loan'), ('dependency', 'stale contract'),
                           ('counterfeit', 'differs from replay')]:
        data = json.loads(original)
        rows = {r['function']: r for r in data['functions']}
        child = rows['Effects.change']
        caller = rows['Effects.fill']
        call = next(e for e in caller['events'] if e['kind'] == 'call')
        if change == 'omitted':
            child['may_write'] = []
        elif change == 'wrong-type':
            call['arguments'][0]['type'] = 'Bytes'
        elif change == 'alias':
            call['arguments'][0]['place'] = 's'
        elif change == 'dependency':
            call['contract_sha256'] = '0' * 64
        else:
            # Even a locally consistent rehashed closure is not an issuer.
            rows['Effects.main']['body_sha256'] = '0' * 64
            row = rows['Effects.main']
            del row['contract_sha256']
            row['contract_sha256'] = hashlib.sha256(json.dumps(row, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
        packet.write_text(json.dumps(data))
        rejected = verify(code=1)
        assert reason in rejected['error'], (change, rejected)
    packet.write_bytes(original)
    # Changing a callee without changing its write set still invalidates transitive consumers.
    source.write_text(text.replace('x.value+1', 'x.value+2'))
    altered = json.loads(run(compiler, 'check', source, '--proof-native', '--format', 'json',
                             '--receipts', root / 'next').stdout.splitlines()[-1])
    rows = json.loads((Path(altered['receipts']) / 'proofs/proof-native.json').read_bytes())['functions']
    changed = {row['function'] for row in rows if row['contract_sha256'] != functions[row['function']]['contract']}
    assert changed == {'Effects.change', 'Effects.combine', 'Effects.fill', 'Effects.main'}, changed
    print('Nested effects, sibling loans, shared reads, 5 forged contracts and selective invalidation passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', type=Path, required=True)
    parser.add_argument('--self-hosted', type=Path)
    args = parser.parse_args()
    os.environ['CARGO_NET_OFFLINE'] = 'true'
    with tempfile.TemporaryDirectory() as work:
        root = Path(work).resolve()
        (root / 'Cargo.toml').write_text('[workspace]\n')
        exercise(root, args.compiler.resolve(), args.self_hosted.resolve() if args.self_hosted else None)
