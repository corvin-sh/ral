#!/usr/bin/env python3
"""Check the closed RAL primitive implementation, proofs and actual evaluator.

This runner checks retained author-controlled Lean sources; it is not an
admission sandbox for arbitrary hostile Lean metaprograms.
"""
from __future__ import annotations
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from bootstrap_support.evidence import DEFAULT_COMMAND_TIMEOUT, command_timeout, digest, run, safe_environment, save
from proofs.check import ALLOWED_AXIOMS, AXIOM_REPORT
from proofs.domain_contract import DOMAIN_PROOFS, DOMAIN_DEFINITIONS, DOMAIN_RUNNER_DEFINITIONS
from proofs.constructive_contract import CONSTRUCTIVE_PROOFS, CONSTRUCTIVE_DEFINITIONS
from proofs.native_build import native_build_slot

MODULES = {
    "Data": ["checkValue_sound", "checkValue_complete", "validateValue_exact", "lookup_exact"],
    "Term": ["Renaming.lift_identity", "Term.rename_identity", "Substitution.lift_identity", "Term.substitute_identity"],
    "Binding": ["Renaming.lift_compose", "Term.rename_compose", "Substitution.lift_bound", "Substitution.lift_free",
                "Term.substitute_single_bound", "Term.substitute_single_free", "resolveName_shadow", "resolveName_outer"],
    "Substitution": ["Substitution.lift_renamed", "Term.rename_substitute", "Substitution.lift_after_renaming",
                     "Term.substitute_rename", "Substitution.lift_composed", "Term.substitute_compose"],
    "Check": ["admitted_source_exact", "check_sound"],
    "Machine": [],
    "State": ["Environment.read_after_write", "Environment.write_preserves_other"],
    "Safety": ["progress", "no_stuck", "world_wellFormed", "step_preserves_world", "execute_preserves_world",
               "runRaw_source_exact", "runRaw_executes_checked", "admission_cannot_alias", "literal_not_divergent",
               "literal_zero_budget", "literal_sufficient_budget", "literal_cell_refusal"],
    "Budget": ["execute_budget", "evaluate_budget"],
    "Observe": [],
    "Scenarios": ["failure_keeps_effects", "steps_keep_published_prefix", "cells_refuse_publication_before_effect",
                  "list_fold_result", "tree_fold_result", "shadowed_substitution"],
}
DEFINITIONS = ["checkValue", "validateValue", "Term.rename", "Term.substitute", "check",
               "Environment.update", "step", "execute", "runRaw"]
MODULE_PROOFS = {
    "Composition": ["step_append", "Reaches.trans", "Reaches.append", "execute_next",
                    "Reaches.execute_prefix", "Reaches.execute", "Reaches.bind", "Reaches.call"],
    "Function": ["PureFunction.executes", "PureFunction.call_reaches", "PureFunction.compose_meaning",
                 "PureFunction.composition_associative", "PureFunction.identity_left", "PureFunction.identity_right"],
    "Module": ["Module.definition_eliminates", "Module.import_exact", "Module.import_sound", "Module.Certificate.strengthen",
               "Module.Certificate.compose", "Module.link_preserves_dependencies", "Module.identity_distinguishes",
               "Module.body_distinguishes", "Module.dependency_distinguishes", "Module.definition_executes"],
    "Counter": ["Counter.advanceTwice_count", "Counter.instantiated_meaning", "Counter.instance_executes", "Counter.representation_independent"],
    "CounterImplementations": ["Counter.scalarCertificate", "Counter.pairCertificate", "Counter.scalar_count", "Counter.pair_count"],
    "Interaction": ["Interaction.producerCertificate", "Interaction.consumerCertificate", "Interaction.composition_law",
                    "Interaction.conditionalPipeline", "Interaction.validPipeline", "Interaction.invalidCompatibility",
                    "Interaction.individually_correct_but_incompatible"],
    "ModuleReuse": ["ModuleReuse.aliasCertificate", "ModuleReuse.equivalent_definition", "ModuleReuse.transport_certificate",
                    "ModuleReuse.transported_scalar", "ModuleReuse.unused_dependency_still_bound"],
    "CounterClient": ["Counter.Client.initialized_count", "Counter.Client.scalar_client", "Counter.Client.pair_client",
                      "Counter.Client.worlds_distinct", "Counter.Client.exact_runtime"],
}
MODULE_DEFINITIONS = ["PureResult", "PureResult.value", "PureResult.steps", "PureResult.cells",
                      "PureFunction", "PureFunction.code", "PureFunction.run", "PureFunction.correct",
                      "PureFunction.meaning", "PureFunction.steps", "PureFunction.cells",
                      "Continuation.append", "Control.append", "PureFunction.compose", "PureFunction.identity",
                      "PureFunction.successor", "PureFunction.incrementPair", "Module.importDefinition", "Module.link",
                      "Counter.instantiate", "Counter.twiceCode", "Interaction.constant", "Counter.Client.runExact"]
SURFACE_PROOFS = {
    "Surface": ["Surface.Expr.lower_correct", "Surface.Expr.execution_preserved", "Surface.elaborate_correct",
                "Surface.Expanded.execution_preserved", "Surface.Expanded.renaming", "Surface.Expanded.substitution"],
    "Forms": ["Surface.Expr.atom_meaning", "Surface.Expr.unary_meaning", "Surface.Expr.binary_meaning",
              "Surface.Expr.ternary_meaning", "Surface.quote_meaning", "Surface.quote_lower", "Surface.quote_execution"],
    "Template": ["Surface.Named.Scope.apply_length", "Surface.Named.Scope.push_depth",
                 "Surface.Named.Scope.bound_le_depth", "Surface.Named.Template.fill_scoped"],
    "Named": ["Surface.Named.Reference.unique", "Surface.Named.Reference.lookup", "Surface.Named.Reference.anonymous_not_named",
              "Surface.Named.resolve_complete", "Surface.Named.Meaning.unique", "Surface.Named.collect_success",
              "Surface.Named.lower_sound", "Surface.Named.lower_complete", "Surface.Named.Admitted.source_exact",
              "Surface.Named.Admitted.execution_preserved", "Surface.Named.Reference.in_range",
              "Surface.Named.Rule.meaning_scoped", "Surface.Named.Meaning.scoped"],
    "SurfaceText": ["Surface.Text.Decodes.unique", "Surface.Text.decode_complete", "Surface.Text.Program.text_exact",
                    "Surface.Text.Program.decode_exact", "Surface.Text.Program.meaning_exact", "Surface.Text.Program.code_exact",
                    "Surface.Text.elaborate_sound", "Surface.Text.Program.execution_preserved"],
    "SurfaceData": ["Surface.Text.type_roundtrip", "Surface.Text.description_roundtrip", "Surface.Text.value_roundtrip"],
    "NamedForms": ["Surface.Named.fill_recordTemplate", "Surface.Named.fill_fieldTemplate"],
    "Destructure": ["Surface.Destructure.erase_code", "Surface.Destructure.form_meaning",
                    "Surface.Destructure.anonymous_preserves_outer", "Surface.Destructure.enter_body", "Surface.Destructure.evaluation_once"],
    "SurfaceCli": ["Surface.Cli.run_semantics"],
    "SurfaceRun": [],
}
SURFACE_DEFINITIONS = ["Surface.Expr.meaning", "Surface.Expr.lower", "Surface.elaborate", "Surface.Named.resolve",
                       "Surface.Named.lower", "Surface.Named.admit", "Surface.Text.decode", "Surface.Text.parse",
                       "Surface.Text.elaborate", "Surface.Text.typeOf", "Surface.Text.descriptionOf", "Surface.Text.valueOf",
                       "Surface.Named.registry", "Surface.Destructure.registry", "Surface.Destructure.code",
                       "Surface.Cli.inputOf", "Surface.Cli.run", "Surface.Named.Template.fill"]
STDLIB_PROOFS = {
    # Buffer capacities use the existing binary implementation, including in
    # profiles below domains. Reuse its fixed proof inventory rather than copy it.
    **{name: DOMAIN_PROOFS[name] for name in (
        "BinaryWordData", "BinaryWord", "BinaryNaturalData",
        "BinaryNatural", "SequenceTraversal", "BinaryNaturalAdd")},
    "PureTerm": ["Reaches.one", "Reaches.frame", "Checked.parts_pair", "Checked.branch_left", "Checked.branch_right",
                 "Checked.asNat_nat", "PureTerm.executes", "PureTerm.cases_value", "PureTerm.ref_value",
                 "PureTerm.literal_value", "PureTerm.call_value", "PureTerm.pair_value", "PureTerm.first_value",
                 "PureTerm.second_value", "PureTerm.left_value", "PureTerm.right_value", "PureTerm.bind_value",
                 "PureTerm.successor_value", "PureTerm.unroll_value", "PureTerm.toFunction_meaning"],
    "PureNatFold": ["PureTerm.natLoop_correct", "PureTerm.natFold_value", "PureTerm.natLoop_call_value"],
    "LibraryArithmetic": ["Library.boolean_true", "Library.boolean_false", "Library.add_loop", "Library.add_spec",
                          "Library.add_steps", "Library.add_cells", "Library.predecessor_loop", "Library.predecessor_spec",
                          "Library.predecessor_steps", "Library.predecessor_cells", "Library.subtract_loop",
                          "Library.subtract_spec", "Library.zero_loop", "Library.isZero_spec", "Library.lessEqual_spec",
                          "Library.equal_spec"],
    "SequenceData": ["Library.sequenceValues_sequence", "Library.sequence_sequenceValuesRaw",
                     "Library.sequence_sequenceValues", "Library.sequence_injective"],
    "PureSequenceFold": ["PureTerm.sequenceFold_value", "PureTerm.sequenceFold_value_correct"],
    "LibrarySequence": ["Library.sequenceCons_value", "Library.length_loop", "Library.length_spec",
                        "Library.length_steps", "Library.length_cells", "Library.map_loop", "Library.map_spec",
                        "Library.head_empty", "Library.head_cons", "Library.tail_empty", "Library.tail_cons",
                        "Library.head_spec", "Library.drop_loop", "Library.drop_spec", "Library.index_spec",
                        "Library.index_out_of_bounds", "Library.append_loop", "Library.append_spec"],
    "LibraryBuffer": ["Library.emptyBuffer_spec", "Library.emptyBuffer_fits", "Library.indexedLength_spec",
                      "Library.bufferAppendCheck_spec",
                      "Library.bufferAppend_spec", "Library.bufferAppend_preserves_bound", "Library.bufferAppend_rejects_invalid",
                      "Library.bufferRead_spec", "Library.bufferRead_within_capacity", "Library.boundedNat_spec", "Library.byte_spec"],
    "LibraryEncoding": ["Library.frame_spec", "Library.unframeCons_spec", "Library.unframe_empty", "Library.unframe_cons",
                        "Library.unframe_frame", "Library.unframe_rejects_mismatch", "Library.unframe_rejects_trailing"],
    "LibraryMap": ["Library.entryValue_entry", "Library.entry_entryValue", "Library.entriesValues_entries",
                   "Library.entries_entriesValues", "Library.entries_injective", "Library.lookup_loop",
                   "Library.mapLookup_spec", "Library.mapPut_spec", "Library.mapLookup_put", "Library.erase_loop",
                   "Library.mapErase_spec", "Library.lookupModel_erase", "Library.mapLookup_erase"],
    "LibraryOrder": ["Library.Order.reflexive", "Library.insertModel_perm", "Library.insertModel_sorted",
                     "Library.sortModel_perm", "Library.sortModel_sorted", "Library.lessEqual_checked_spec"],
    "LibrarySort": ["Library.insert_loop", "Library.sortInsert_spec", "Library.sort_loop", "Library.sort_spec",
                    "Library.sort_permutation", "Library.sort_ordered", "Library.sort_executes"],
    "LibraryEquality": ["Library.zipStep_left_empty", "Library.zipStep_right_empty", "Library.zipStep_cons",
                        "Library.continueComparison_false", "Library.continueComparison_true", "Library.finishComparison_false",
                        "Library.repeatComparison_false", "Library.finishComparison_repeat", "Library.sequenceEqual_spec"],
    "LibraryFind": ["Library.findIndex_loop", "Library.findIndex_spec", "Library.firstIndex_absent", "Library.firstIndex_present"],
    "CompilerArena": ["Library.arenaAllocate_spec", "Library.arenaAllocated_fits", "Library.arenaAllocated_read",
                      "Library.arenaAllocated_preserves", "Library.arenaAllocate_full"],
    "CompilerSymbols": ["Library.intern_spec", "Library.intern_existing", "Library.intern_full_absent", "Library.internModel_sound",
                        "Library.internModel_preserves_unique", "Library.internValue_some_injective", "Library.intern_success_model",
                        "Library.intern_valid_handle", "Library.intern_preserves_unique"],
    "CompilerTokens": ["Checked.nat_eta", "Checked.pair_eta", "Library.token_eta", "Library.validateToken_spec",
                       "Library.validateToken_checked_spec", "Library.tokenRead_spec", "Library.tokenRead_succeeds"],
    "CompilerDiagnostics": ["Library.orderDiagnostics_spec", "Library.orderDiagnostics_permutation", "Library.orderDiagnostics_ordered"],
    "CompilerPreparation": ["Library.partitionTokensBody_spec", "Library.partitionTokens_loop", "Library.partitionTokens_spec",
                            "Library.prepareTokens_spec", "Library.prepareTokens_valid", "Library.prepareTokens_diagnostics_invalid",
                            "Library.prepareTokens_complete", "Library.prepareTokens_diagnostics_ordered", "Library.prepareTokens_executes"],
    "LibraryScenarios": [],
}
STDLIB_DEFINITIONS = [
    "PureTerm", "PureTerm.code", "PureTerm.run", "PureTerm.correct",
    "PureTerm.ref", "PureTerm.literal", "PureTerm.bind", "PureTerm.call", "PureTerm.toFunction", "PureTerm.successor",
    "PureTerm.first", "PureTerm.second", "PureTerm.left", "PureTerm.right", "PureTerm.roll", "PureTerm.unroll",
    "PureTerm.pair", "PureTerm.cases", "PureTerm.natLoopRun", "PureTerm.natFold", "PureTerm.repeatValue",
    "PureTerm.sequenceFoldRun", "PureTerm.sequenceFold", "Library.boolean", "Library.add", "Library.predecessor",
    "Library.subtract", "Library.isZero", "Library.lessEqual", "Library.equal", "Library.sequence",
    "Library.sequenceValuesRaw", "Library.sequenceValues", "Library.sequenceCons", "Library.length", "Library.map",
    "Library.head", "Library.tail", "Library.optional", "Library.drop", "Library.index", "Library.append",
    "Library.buffer", "Library.BufferFits", "Library.emptyBuffer", "Library.indexedLength",
    "Library.bufferAppend", "Library.bufferRead",
    "Library.boundedNat", "Library.byte", "Library.frame", "Library.unframe", "Library.entry", "Library.entries",
    "Library.entryValue", "Library.entriesValues", "Library.lookupModel", "Library.mapLookup", "Library.mapPut",
    "Library.eraseModel", "Library.mapErase", "Library.insertModel", "Library.sortModel", "Library.ascending",
    "Library.descendingCompare", "Library.descending", "Library.keyCompare", "Library.byKey", "Library.sortInsert",
    "Library.sort", "Library.natEquality", "Library.comparisonState", "Library.zipStep", "Library.continueComparison",
    "Library.finishComparison", "Library.sequenceEqual", "Library.sequenceEquality", "Library.indexValue",
    "Library.findIndex", "Library.arenaAllocate", "Library.intern", "Library.internModel", "Library.internValue",
    "Library.token", "Library.tokenStart", "Library.tokenLength", "Library.tokenKind", "Library.TokenFits",
    "Library.validateToken", "Library.tokenRead", "Library.diagnosticOrder", "Library.orderDiagnostics",
    "Library.partitionTokens", "Library.partitionTokensStep", "Library.prepareTokens",
]
AUTOMATION_PROOFS = {
    "VC": ["VC.wp_eq", "VC.wp_sound", "VC.triple_sound", "VC.evaluate_sound", "VC.runRaw_sound",
           "VC.wp_done", "VC.wp_zero", "VC.wp_evaluate_zero", "VC.wp_step", "VC.wp_next",
           "VC.wp_insufficient_cells", "VC.wp_failure", "VC.wp_fail", "VC.wp_reaches",
           "VC.wp_reaches_success", "VC.wp_reaches_exact", "VC.wp_pureFunction",
           "VC.wp_pureFunction_exact", "VC.wp_pureTerm", "VC.pureFunction_spec"],
    "Solver": [],
    "BufferedClient": ["Library.appendTwo_meaning"],
    "BufferedClientProof": ["Library.appendTwo_vc", "Library.appendTwo_operational_vc",
                            "Library.appendTwo_verified", "Library.appendTwo_reject_vc",
                            "Library.appendTwo_reject_verified"],
    "VCScenarios": ["VCScenarios.effectPrefix_reaches", "VCScenarios.effectSuccess_reaches",
                    "VCScenarios.effectSuccess_wp", "VCScenarios.effectFailure_wp",
                    "VCScenarios.publication_refusal_wp", "VCScenarios.zero_control_wp"],
}
AUTOMATION_DEFINITIONS = [
    "VC.Pred", "VC.satisfies", "VC.controlWP",
    "Library.appendTwo", "Library.appendTwoMeaning", "Library.AppendTwoSpecification",
    "Library.AppendTwoRejectSpecification", "VCScenarios.pureWorld", "VCScenarios.effectWorld",
    "VCScenarios.publishedWorld", "VCScenarios.beforePublication", "VCScenarios.suffixEnv",
    "VCScenarios.effectPrefix", "VCScenarios.effectSuccess", "VCScenarios.effectFailure",
    "VCScenarios.publication",
]
NATIVE_PROOFS = {
    "NativeCode": [],
    "Native": ["Native.eraseEnvironment_empty", "Native.eraseEnvironment_cons",
               "Native.lookupValue_erase", "Native.updateValue_erase", "Native.asNat_erase",
               "Native.parts_erase", "Native.branch_erase", "Native.unroll_erase",
               "Native.step_preservation", "Native.terminal_erase", "Native.execute_zero",
               "Native.source_execute_zero", "Native.execute_succ", "Native.source_execute_succ",
               "Native.execute_preservation", "Native.evaluate_preservation",
               "Native.compiled_not_stuck", "Native.outcome_transfer"],
    "NativeGraph": ["Native.Graph.compile_topological", "Native.Graph.decode_compile"],
    "NativeRender": ["Native.Rust.parse_tokens", "Native.Rust.lex_render",
                     "Native.Rust.lexicalAgreement", "Native.Rust.render_link",
                     "Native.Rust.check_tokens", "Native.Rust.check_sound",
                     "Native.Rust.reject_changed_meaning", "Native.Rust.checkText_render",
                     "Native.Rust.checkText_sound", "Native.Rust.reject_changed_text"],
    "NativeRun": ["Native.Cli.Emitted.semantic_preservation"],
}
NATIVE_DEFINITIONS = [
    "Native.shape", "Native.compile", "Native.lookupValue", "Native.updateValue",
    "Native.asNat", "Native.parts", "Native.branch", "Native.unroll",
    "Native.step", "Native.execute", "Native.evaluate", "Native.eraseEnvironment",
    "Native.eraseWorld", "Native.eraseContinuation", "Native.eraseControl",
    "Native.eraseStepResult", "Native.eraseOutcome",
    "Native.Graph.Block.resolve", "Native.Graph.decodeNodes", "Native.Graph.decode",
    "Native.Graph.compile", "Native.Rust.prepare", "Native.Rust.parseGraph",
    "Native.Rust.tokens", "Native.Rust.parse", "Native.Rust.height",
    "Native.Rust.spell", "Native.Rust.render", "Native.Rust.lex", "Native.Rust.parseText",
    "Native.Rust.check", "Native.Rust.checkText",
    "Native.Cli.emit", "Native.Cli.checkRendered", "Native.Cli.Emitted.schema",
    "Native.Cli.Emitted.mainText",
]
EFFECT_PROOFS = {
    "EffectPermissions": [
        "Native.Effects.frame_refl", "Native.Effects.frame_events", "Native.Effects.frame_trans",
        "Native.Effects.lookupValue_update_other", "Native.Effects.frame_update",
        "Native.Effects.stepSafe_next_iff", "Native.Effects.stepSafe_success_iff",
        "Native.Effects.stepSafe_failure_iff", "Native.Effects.stepSafe_stuck_iff",
        "Native.Effects.step_safe", "Native.Effects.worldSafe_refl", "Native.Effects.worldSafe_trans",
        "Native.Effects.execute_safe", "Native.Effects.execute_frame", "Native.Effects.execute_silent",
        "Native.Effects.evaluate_safe", "Native.Effects.evaluate_frame", "Native.Effects.evaluate_silent",
        "Native.Effects.compatible_iff", "Native.Effects.compatible_symm",
        "Native.Effects.incompatible_write_read", "Native.Effects.put_get_allowed",
        "Native.Effects.compatible_publish_false", "Native.Effects.compatibleWith_iff",
        "Native.Effects.restorationAllowed_iff", "Native.Effects.restorationAllowed_empty",
        "Native.Effects.restoration_rejected_by_active_reader", "Native.Effects.sharedBorrow_compatible",
        "Native.Effects.sharedBorrow_owner_read", "Native.Effects.sharedBorrow_borrower_read",
        "Native.Effects.sharedBorrow_owner_no_write", "Native.Effects.sharedBorrow_borrower_no_write",
        "Native.Effects.sharedBorrow_borrower_silent", "Native.Effects.sharedBorrow_original_incompatible",
        "Native.Effects.sharedBorrow_restoration_rejected",
    ],
    "RuntimeEffects": [
        "Native.External.drive_terminal", "Native.External.drive_emit_accepted",
        "Native.External.drive_emit_failed", "Native.External.drive_emit_cells_refused",
        "Native.External.drive_emit_steps_refused", "Native.External.drive_all_accepted",
        "Native.External.drive_budgets", "Native.External.step_trace",
        "Native.External.drive_acknowledged_trace", "Native.External.acknowledged_trace_prefix",
        "Native.External.policy_keep", "Native.External.policy_success",
        "Native.External.policy_unsuccessful", "Native.External.policy_io_failure",
        "Native.External.policy_language_failure", "Native.External.run_io_failure",
        "Native.External.policy_preserves_observation", "Native.External.policy_preserves_events",
        "Native.External.policy_preserves_budgets", "Native.External.policy_preserves_successful",
        "Native.External.policy_restores_memory", "Native.External.run_budgets",
        "Native.External.publication_then_failure", "Native.External.publication_prevents_full_world_rollback",
    ],
    "RuntimeEffectPrograms": ["RuntimeEffectPrograms.native_execution"],
    "RuntimeEffectContracts": [
        "RuntimeEffectContracts.drive_safe", "RuntimeEffectContracts.policy_safe",
        "RuntimeEffectContracts.run_safe", "RuntimeEffectContracts.silent_publication",
        "RuntimeEffectContracts.drive_silent", "RuntimeEffectContracts.compiled_silent",
        "RuntimeEffectContracts.compiled_safe", "RuntimeEffectContracts.put_admitted",
        "RuntimeEffectContracts.put_refused", "RuntimeEffectContracts.failedAppend_empty",
        "RuntimeEffectContracts.failedAppend_complete", "RuntimeEffectContracts.failedAppend_not_absence",
        "RuntimeEffectContracts.success_allowed", "RuntimeEffectContracts.failure_allowed",
        "RuntimeEffectContracts.twice_allowed", "RuntimeEffectContracts.borrowed_allowed",
        "RuntimeEffectContracts.readonly_allowed", "RuntimeEffectContracts.packed_allowed",
        "RuntimeEffectContracts.loan_compatible", "RuntimeEffectContracts.live_loan_blocks_restoration",
        "RuntimeEffectContracts.ended_loan_allows_restoration", "RuntimeEffectContracts.owner_write_suspended",
        "RuntimeEffectContracts.borrowed_frame", "RuntimeEffectContracts.borrowed_no_io",
    ],
    "RuntimeEffectsRun": [],
}
EFFECT_DEFINITIONS = [
    "Native.Effects.readAllowed", "Native.Effects.writeAllowed", "Native.Effects.codeAllowed",
    "Native.Effects.continuationAllowed", "Native.Effects.controlAllowed", "Native.Effects.Frame",
    "Native.Effects.stepWorld", "Native.Effects.outcomeWorld", "Native.Effects.WorldSafe",
    "Native.Effects.compatible", "Native.Effects.compatibleWith", "Native.Effects.restorationAllowed",
    "Native.Effects.sharedBorrow", "Native.External.Outcome.world", "Native.External.Outcome.stepsLeft",
    "Native.External.Outcome.cellsLeft", "Native.External.Outcome.successful",
    "Native.External.Outcome.withMemory", "Native.External.publication", "Native.External.drive",
    "Native.External.applyPolicy", "Native.External.run",
    "RuntimeEffectPrograms.store", "RuntimeEffectPrograms.address", "RuntimeEffectPrograms.otherAddress",
    "RuntimeEffectPrograms.packedAddress", "RuntimeEffectPrograms.increment", "RuntimeEffectPrograms.publish",
    "RuntimeEffectPrograms.failureCode", "RuntimeEffectPrograms.success", "RuntimeEffectPrograms.failure",
    "RuntimeEffectPrograms.twice", "RuntimeEffectPrograms.borrowed", "RuntimeEffectPrograms.readonly",
    "RuntimeEffectPrograms.packed", "RuntimeEffectPrograms.select", "RuntimeEffectContracts.FailedAppend",
    "RuntimeEffectContracts.publisher", "RuntimeEffectContracts.owner", "RuntimeEffectContracts.loan",
    "RuntimeEffectContracts.packedOwner", "RuntimeEffectCli.schedule", "RuntimeEffectCli.policyOf",
    "RuntimeEffectCli.failureAtOf", "RuntimeEffectCli.render", "RuntimeEffectCli.emit", "RuntimeEffectCli.run",
]


def module_build_order(output: Path, modules: dict[str, list[str]]) -> list[str]:
    """Order only selected modules using their already-frozen import headers."""
    dependencies = {}
    for name in modules:
        data = (output / "Ral" / (name + ".lean")).read_bytes()
        dependencies[name] = []
        for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
            for dependency in imports.split():
                if not dependency.startswith("Ral."):
                    continue
                selected = dependency.removeprefix("Ral.")
                if selected not in modules:
                    raise ValueError("missing selected Ral dependency: Ral." + name +
                                     " imports " + dependency)
                dependencies[name].append(selected)

    ordered, path = [], []
    active, complete = set(), set()

    def visit(name):
        if name in complete:
            return
        if name in active:
            cycle = path[path.index(name):] + [name]
            raise ValueError("Ral import cycle: " + " -> ".join("Ral." + item for item in cycle))
        active.add(name)
        path.append(name)
        for dependency in dependencies[name]:
            visit(dependency)
        path.pop()
        active.remove(name)
        complete.add(name)
        ordered.append(name)

    for name in modules:
        visit(name)
    return ordered


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--profile", choices=("primitives", "modules", "surface", "stdlib", "automation", "native", "effects", "domains", "constructive"), default="primitives")
    parser.add_argument("--command-timeout", type=int, default=DEFAULT_COMMAND_TIMEOUT,
                        help="Host watchdog seconds for commands without an explicit deadline; not a logical RAL budget")
    args = parser.parse_args()
    if args.command_timeout <= 0:
        parser.error("--command-timeout must be a positive number of seconds")
    groups = [("axioms", MODULES, DEFINITIONS)]
    if args.profile in ("modules", "surface", "stdlib", "automation", "native", "effects", "domains", "constructive"):
        groups.append(("module_axioms", MODULE_PROOFS, MODULE_DEFINITIONS))
    if args.profile in ("surface", "stdlib", "automation", "native", "effects", "domains", "constructive"):
        groups.append(("surface_axioms", SURFACE_PROOFS, SURFACE_DEFINITIONS))
    if args.profile in ("stdlib", "automation", "native", "effects", "domains", "constructive"):
        groups.append(("stdlib_axioms", STDLIB_PROOFS, STDLIB_DEFINITIONS))
    if args.profile in ("automation", "native", "effects", "domains", "constructive"):
        groups.append(("automation_axioms", AUTOMATION_PROOFS, AUTOMATION_DEFINITIONS))
    if args.profile in ("native", "effects", "domains", "constructive"):
        groups.append(("native_axioms", NATIVE_PROOFS, NATIVE_DEFINITIONS))
    if args.profile in ("effects", "domains", "constructive"):
        groups.append(("effect_axioms", EFFECT_PROOFS, EFFECT_DEFINITIONS))
    if args.profile == "domains":
        groups.append(("domain_axioms", DOMAIN_PROOFS, DOMAIN_DEFINITIONS))
        # Executable entry points own auxiliary main declarations; import separately.
        groups.extend(("domain_" + name, {name: []}, definitions)
                      for name, definitions in DOMAIN_RUNNER_DEFINITIONS.items())
    if args.profile == "constructive":
        groups.append(("constructive_axioms", CONSTRUCTIVE_PROOFS, CONSTRUCTIVE_DEFINITIONS))
    modules = {name: theorems for _, group, _ in groups for name, theorems in group.items()}
    domain_dependencies = (
        "Keyed", "Coordination", "Storage", "TransactionComposition", "Observability"
    ) if args.profile == "domains" else ()
    output = args.output.absolute()
    output.mkdir(parents=True, exist_ok=False)
    (output / "Ral").mkdir()
    lean = str(Path.home() / ".elan/bin/lean")
    pin = (ROOT / "proofs/lean-toolchain").read_text().strip()
    environment = safe_environment(ELAN_TOOLCHAIN=pin, LEAN_PATH=str(output))
    manifest = {"status": "failed", "errors": [], "commands": {}, "sources": {}, "negative_controls": [],
                "allowed_axioms": sorted(ALLOWED_AXIOMS), "ELAN_TOOLCHAIN": pin, "LEAN_PATH": str(output),
                "profile": args.profile,
                "command_timeout_seconds": args.command_timeout,
                "scope": "closed selected P0 proof profile; native/effects prove all-P0 lowering and Rust text linkage; effects add sequential permissions/resource/acknowledged-I/O composition; domains add the explicitly listed library contract, not whole domain-library inventory acceptance; constructive adds parameterized sorting and typed finite composition with task-bound certificates; explicit Rust/runtime/OS/adapter premises; no hostile Lean sandbox or full production RAL migration",
                "started_epoch": time.time()}

    def execute(name, argv, *, timeout=None):
        timeout = command_timeout(manifest, timeout)
        with native_build_slot(argv) as queue_seconds:
            record = run(name, argv, output, output / "commands" / name, timeout=timeout, env=environment)
        if len(argv) > 1 and argv[0] == "cargo" and argv[1] == "build":
            record["build_queue_seconds"] = queue_seconds
        manifest["commands"][name] = record
        return record

    def text(name):
        return ((output / "commands" / name / "stdout").read_text() +
                (output / "commands" / name / "stderr").read_text())

    def require(ok, message):
        if not ok:
            manifest["errors"].append(message)

    def check_compilation(name, record, failure):
        if record["status"] != "exited" or record["returncode"] != 0:
            raise RuntimeError(failure)
        if re.search(r"(?:^|\n)(?:[^\n]*:\d+:\d+:\s*)?error\s*:|\bsorryAx\b|declaration uses ['\"`]sorry['\"`]", text(name)):
            raise RuntimeError("error/admitted proof in " + name)

    def reports(name, expected):
        found = {}
        duplicate = False
        for match in AXIOM_REPORT.finditer(text(name)):
            key = match.group(1)
            duplicate |= key in found
            found[key] = [x.strip() for x in (match.group(2) or "").split(",") if x.strip()]
        good = (not duplicate and found.keys() == expected and
                all(set(dependencies) <= ALLOWED_AXIOMS for dependencies in found.values()))
        return good, found

    runtime_pool = None
    library_runtime = None
    try:
        for name in modules:
            source = ROOT / "proofs/Ral" / (name + ".lean")
            data = source.read_bytes()
            manifest["sources"][str(source.relative_to(ROOT))] = digest(data)
            (output / "Ral" / source.name).write_bytes(data)
        for source in [Path(__file__), ROOT / "proofs/lean-toolchain", ROOT / "proofs/check.py",
                       ROOT / "bootstrap_support/evidence.py"]:
            manifest["sources"][str(source.relative_to(ROOT))] = digest(source.read_bytes())
        shutil.copyfile(__file__, output / "runner-source.py")
        if args.profile in ("automation", "native", "effects", "domains", "constructive"):
            for name in ("solver_bridge.py", "solver_checks.py", "automation_checks.py"):
                source = ROOT / "proofs" / name
                manifest["sources"][str(source.relative_to(ROOT))] = digest(source.read_bytes())
                shutil.copyfile(source, output / name)
        if args.profile == "constructive":
            for name in ("constructive_contract.py", "constructive_checks.py", "constructive_admission.py"):
                source = ROOT / "proofs" / name
                manifest["sources"][str(source.relative_to(ROOT))] = digest(source.read_bytes())
                shutil.copyfile(source, output / name)
        if args.profile == "domains":
            for name in (*(name + ".lean" for name in domain_dependencies), "domain_contract.py"):
                source = ROOT / "proofs" / name
                manifest["sources"][str(source.relative_to(ROOT))] = digest(source.read_bytes())
                shutil.copyfile(source, output / name)
        build_order = module_build_order(output, modules)
        manifest["module_build_order"] = build_order
        version = execute("version", [lean, "--version"])
        require(version["returncode"] == 0 and "Lean (version 4.36.0," in text("version") and
                "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in text("version"), "wrong Lean pin")
        for name in domain_dependencies:
            dependency = execute(name, [lean, "-R", str(output), "-o", str(output / (name + ".olean")),
                                        str(output / (name + ".lean"))])
            check_compilation(name, dependency, "original dependency failed: " + name)
        for name in build_order:
            options = (["-Dral.smt.bridge=" + str(output / "solver_bridge.py"),
                        "-Dral.smt.output=" + str(output / "automation/queries")]
                       if name == "BufferedClientProof" else [])
            record = execute(name, [lean, *options, "-R", str(output), "-o", str(output / "Ral" / (name + ".olean")),
                                    str(output / "Ral" / (name + ".lean"))])
            check_compilation(name, record, "module failed: " + name)
        manifest["axiom_reports"] = {}
        manifest["theorem_names"] = sorted("Ral." + theorem for names in modules.values() for theorem in names)
        for label, group, definitions in groups:
            expected = {"Ral." + theorem for names in group.values() for theorem in names}
            expected.update("Ral." + definition for definition in definitions)
            driver = "\n".join(["import Ral." + name for name in group] +
                               ["#check " + name + "\n#print axioms " + name for name in sorted(expected)]) + "\n"
            file = output / (label + ".lean")
            file.write_text(driver)
            axiom_command = execute(label, [lean, str(file)])
            check_compilation(label, axiom_command, "axiom command failed: " + label)
            acceptable, axioms = reports(label, expected)
            manifest["axiom_reports"].update(axioms)
            if not acceptable:
                raise RuntimeError("axiom/declaration closure failed: " + label)
        if args.profile in ("stdlib", "automation", "native", "effects", "domains", "constructive"):
            runtime_pool = ThreadPoolExecutor(max_workers=1)
            library_runtime = runtime_pool.submit(
                execute, "stdlib_runtime", [lean, "--run", str(output / "Ral/LibraryScenarios.lean")], timeout=900)
        smoke = execute("runtime", [lean, "--run", str(output / "Ral/Scenarios.lean")])
        require(smoke["returncode"] == 0, "actual evaluator scenarios failed")
        manifest["runtime_observations"] = (output / "commands/runtime/stdout").read_text().splitlines()
        diagnostic_file = output / "valid_error_binder.lean"
        diagnostic_file.write_text(
            "theorem counterfeit (error : True) : True := error\n"
            "#check counterfeit\n#print axioms counterfeit\n")
        diagnostic_record = execute("valid_error_binder", [lean, str(diagnostic_file)])
        check_compilation("valid_error_binder", diagnostic_record, "valid theorem rejected")
        diagnostic_ok, diagnostic_axioms = reports("valid_error_binder", {"counterfeit"})
        require(diagnostic_ok, "valid theorem axiom closure rejected")
        manifest["diagnostic_positive_control"] = {
            "accepted": diagnostic_ok, "axioms": diagnostic_axioms}
        controls = {
            "forged_value": ("def bad : Ral.Checked .nat := ⟨.unit, Ral.HasType.nat⟩\n", 1),
            "forged_binding": ("def bad : Ral.Term [] .nat [] .nat := .variable .zero\n", 1),
            "forged_source": ("def bad : Ral.CheckedSource [] .nat [] (.literal .nat (.nat 2)) :=\n"
                              "  ⟨.nat, .literal (Ral.Checked.nat 1), rfl⟩\n", 1),
            "false_rollback": ("theorem counterfeit : Ral.runScenario Ral.failureProgram =\n"
                               "  .failure 9 [.nat 3] [] := by decide\n#print axioms counterfeit\n", 1),
            "admitted_proof": ("theorem counterfeit : False := by sorry\n#print axioms counterfeit\n", 0),
            "unused_admitted_proof": ("example : False := by sorry\n"
                                      "theorem counterfeit : True := True.intro\n"
                                      "#print axioms counterfeit\n", 0),
            "hidden_axiom": ("axiom invented : False\ntheorem intermediary : False := invented\n"
                             "theorem counterfeit : False := intermediary\n#print axioms counterfeit\n", 0),
        }
        for name, (body, expected_exit) in controls.items():
            file = output / (name + ".lean")
            file.write_text("import Ral.Scenarios\n" + body)
            record = execute(name, [lean, str(file)])
            policy_ok, dependencies = reports(name, {"counterfeit"})
            accepted = (record["returncode"] == 0 and policy_ok and
                        not re.search(r"\bsorryAx\b|declaration uses ['\"`]sorry['\"`]", text(name)))
            require(record["status"] == "exited" and record["returncode"] == expected_exit and not accepted,
                    "negative proof accepted: " + name)
            manifest["negative_controls"].append({"name": name, "exit": record["returncode"],
                                                   "accepted": accepted, "axioms": dependencies})
        if args.profile in ("modules", "surface", "stdlib", "automation", "native", "effects", "domains", "constructive"):
            from proofs.module_checks import check_modules
            source = ROOT / "proofs/module_checks.py"
            manifest["sources"][str(source.relative_to(ROOT))] = digest(source.read_bytes())
            shutil.copyfile(source, output / "module-checks-source.py")
            check_modules(output, lean, environment, manifest, execute, require, reports, text)
            if args.profile in ("surface", "stdlib", "automation", "native", "effects", "domains", "constructive"):
                from proofs.surface_checks import check_surface
                check_surface(ROOT, output, lean, execute, reports, require, manifest)
            if args.profile in ("stdlib", "automation", "native", "effects", "domains", "constructive"):
                from proofs.stdlib_checks import check_stdlib
                source = ROOT / "proofs/stdlib_checks.py"
                manifest["sources"][str(source.relative_to(ROOT))] = digest(source.read_bytes())
                shutil.copyfile(source, output / "stdlib-checks-source.py")
                check_stdlib(output, lean, environment, manifest, execute, require, reports, text)
            if args.profile in ("automation", "native", "effects", "domains", "constructive"):
                from proofs.automation_checks import check_automation
                check_automation(ROOT, output, lean, environment, manifest, execute, require)
            if args.profile in ("native", "effects", "domains", "constructive"):
                from proofs.native_checks import check_native
                check_native(ROOT, output, lean, environment, manifest, execute, require)
                from proofs.native_proof_checks import check_native_proof_mutations
                check_native_proof_mutations(ROOT, output, lean, environment, manifest, require)
            if args.profile in ("effects", "domains", "constructive"):
                from proofs.runtime_checks import check_runtime
                from proofs.runtime_proof_checks import check_runtime_proof_controls
                check_runtime(ROOT, output, lean, environment, manifest, execute, require)
                check_runtime_proof_controls(ROOT, output, lean, environment, manifest, execute, require)
            if args.profile == "domains":
                from proofs.binary_checks import check_binary
                from proofs.domain_checks import check_domains
                from proofs.value_checks import check_values
                from proofs.history_checks import check_history
                from proofs.numeric_checks import check_numeric
                from proofs.snapshot_checks import check_snapshots
                from proofs.work_checks import check_work
                from proofs.storage_checks import check_storage
                from proofs.saga_publication_checks import check_saga_publication
                from proofs.retention_checks import check_retention
                from proofs.crypto_checks import check_crypto
                from proofs.evolution_checks import check_evolution
                from proofs.coordination_checks import check_coordination
                from proofs.protocol_checks import check_protocol
                from proofs.storage_access_checks import check_storage_access
                from proofs.scalar_checks import check_scalar
                from proofs.work_lifecycle_checks import check_work_lifecycle
                from proofs.table_constraint_checks import check_table_constraints
                from proofs.transaction_checks import check_transactions
                from proofs.authority_lifecycle_checks import check_authority_lifecycle
                from proofs.result_usage_checks import check_result_usage
                from proofs.table_transaction_checks import check_table_transactions
                from proofs.restore_checks import check_restore
                from proofs.resource_ownership_checks import check_resource_ownership
                from proofs.observability_checks import check_observability
                from proofs.relational_collection_checks import check_relational_collections
                with ThreadPoolExecutor(max_workers=4) as domain_pool:
                    checks = [domain_pool.submit(check, ROOT, output, lean, environment,
                                                 manifest, execute, require)
                              for check in (check_binary, check_domains, check_values, check_history,
                                            check_numeric, check_snapshots, check_work, check_storage,
                                            check_saga_publication, check_retention,
                                            check_crypto, check_evolution, check_coordination,
                                            check_protocol, check_storage_access, check_scalar,
                                            check_work_lifecycle, check_table_constraints,
                                            check_transactions, check_authority_lifecycle,
                                            check_result_usage, check_table_transactions,
                                            check_restore, check_resource_ownership,
                                            check_observability, check_relational_collections)]
                    for checked in checks:
                        checked.result()
            if args.profile == "constructive":
                from proofs.constructive_checks import check_constructive_runtime
                check_constructive_runtime(ROOT, output, lean, environment, manifest, execute, require)
            from proofs.admission_checks import check_admission
            check_admission(ROOT, output, lean, environment, manifest, require)
        if library_runtime is not None:
            smoke = library_runtime.result()
            require(smoke["status"] == "exited" and smoke["returncode"] == 0, "actual standard library scenarios failed")
            observations = [json.loads(line) for line in (output / "commands/stdlib_runtime/stdout").read_text().splitlines()]
            require(len(observations) == 131 and len({row["case"] for row in observations}) == 131,
                    "standard library scenario coverage changed")
            require(all(row["boundaries_passed"] is True and row["evaluations"] ==
                        (1 if row.get("fixed_budget") else (3 if row["cells"] > 0 else 2))
                        for row in observations), "standard library resource boundary observations failed")
            manifest["stdlib_runtime_observations"] = observations
            manifest["stdlib_runtime_evaluations"] = sum(row["evaluations"] for row in observations)
        for name, expected_hash in manifest["sources"].items():
            require(digest((ROOT / name).read_bytes()) == expected_hash, "source changed during verification: " + name)
    except Exception as exc:
        manifest["errors"].append(repr(exc))
    finally:
        if runtime_pool is not None:
            runtime_pool.shutdown(wait=True)
    manifest["command_seconds"] = sum(command["elapsed_seconds"] for command in manifest["commands"].values())
    manifest["elapsed_seconds"] = time.time() - manifest["started_epoch"]
    if not manifest["errors"]:
        manifest["status"] = "passed"
    save(output / "manifest.json", manifest)
    print(json.dumps({"status": manifest["status"], "output": str(output), "errors": manifest["errors"]}))
    return 0 if manifest["status"] == "passed" else 1

if __name__ == "__main__":
    raise SystemExit(main())
