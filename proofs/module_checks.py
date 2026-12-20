"""Proof-carrying-module executable acceptance controls; not a hostile Lean admission sandbox.

Trusted runner contract: snapshot the selected source closure, compile it afresh,
invoke the pinned checker, require the exact declaration/axiom report set, retain
commands and failures, and reject changed source bytes. Reports and process/file
integrity are trusted; hashes do not replace checking the module contracts.
"""
import re

from bootstrap_support.evidence import run, command_timeout

PREFIX = "import Ral.CounterClient\nimport Ral.ModuleReuse\nopen Ral\n"
WRONG_BODY = """def changed : Module.Definition Counter.Implementation :=
  { Counter.scalarDefinition with implementation :=
    { Counter.scalarDefinition.implementation with increment := PureFunction.identity .nat } }
"""
NEGATIVE = {
    "false_module_law": (WRONG_BODY + """theorem counterfeit : Module.Certificate True Counter.specification changed := by
  constructor
  intro _
  constructor
  · rfl
  · intro value; rfl
""", 1),
    "stale_body_certificate": (WRONG_BODY + """def counterfeit : Module.Certificate True Counter.specification changed := Counter.scalarCertificate
""", 1),
    "wrong_module_version": ("""def counterfeit : Module.Certificate True Counter.specification (ModuleReuse.versioned 2) := Counter.scalarCertificate
""", 1),
    "wrong_spec_version": ("""def changedSpec : Module.Specification Counter.Implementation :=
  { Counter.specification with identity := ⟨"counter", 2⟩ }
def counterfeit : Module.Certificate True changedSpec Counter.scalarDefinition := Counter.scalarCertificate
""", 1),
    "same_identity_wrong_contract": ("""def changedSpec : Module.Specification Counter.Implementation :=
  ⟨Counter.specification.identity, fun _ => False⟩
def counterfeit : Module.Certificate True changedSpec Counter.scalarDefinition := Counter.scalarCertificate
""", 1),
    "substituted_instance_dependency": ("""def counterfeit : Counter.Twice (ModuleReuse.versioned 2) := Counter.scalarTwice
""", 1),
    "unchecked_equality_transport": ("""theorem counterfeit (n : Nat)
    (certificate : Module.Certificate True Counter.specification (ModuleReuse.versioned n)) :
    Module.Certificate True Counter.specification (ModuleReuse.equivalentVersion n) := certificate
""", 1),
    "wrong_function_meaning": ("""def counterfeit : PureFunction .nat .nat :=
  { PureFunction.successor with meaning := fun value => Checked.nat (value.asNat + 2) }
""", 1),
    "wrong_function_cost": ("""def counterfeit : PureFunction .nat .nat :=
  { PureFunction.successor with steps := fun _ => 4 }
""", 1),
    "undischarged_interaction": ("""def counterfeit : Module.Certificate True (Module.linkedSpecification Interaction.targetSpec) (Interaction.pipeline 0) :=
  Interaction.conditionalPipeline 0
""", 1),
    "false_interaction": ("""theorem counterfeit : Module.Certificate True (Module.linkedSpecification Interaction.targetSpec) (Interaction.pipeline 0) :=
  (Interaction.conditionalPipeline 0).strengthen (fun _ => ⟨True.intro, True.intro, by intro value; change 10 ≤ 0; decide⟩)
""", 1),
    "transitive_module_axiom": ("""axiom externalCompatibility : Interaction.compatible (Interaction.producer 0).implementation Interaction.consumer.implementation
theorem intermediary : Module.Certificate True (Module.linkedSpecification Interaction.targetSpec) (Interaction.pipeline 0) :=
  (Interaction.conditionalPipeline 0).strengthen (fun _ => ⟨True.intro, True.intro, externalCompatibility⟩)
theorem counterfeit : Module.Certificate True (Module.linkedSpecification Interaction.targetSpec) (Interaction.pipeline 0) := intermediary
#print axioms counterfeit
""", 0),
    "unused_dependency_substitution": ("""def artifact (version : Nat) := Module.link ⟨"constant-link", 1⟩
  (fun (_ : Counter.Implementation) (_ : Unit) => 7)
  (ModuleReuse.versioned version) (⟨⟨"unit", 1⟩, ()⟩ : Module.Definition Unit)
def specification : Module.Specification (Module.Linked Counter.Implementation Unit Nat) :=
  ⟨⟨"constant-law", 1⟩, fun linked => linked.implementation = 7⟩
theorem original : Module.Certificate True specification (artifact 1) := ⟨fun _ => rfl⟩
def counterfeit : Module.Certificate True specification (artifact 2) := original
""", 1),
    "changed_view_stale_certificate": ("""def changed : Module.Definition Counter.Implementation :=
  { Counter.pairDefinition with implementation :=
    { Counter.pairDefinition.implementation with view := fun value => value.parts.1.asNat } }
def counterfeit : Module.Certificate True Counter.specification changed := Counter.pairCertificate
""", 1),
}

EXTENSION = """import Ral.CounterClient
open Ral

def four (dependency : Module.Definition Counter.Implementation) (inst : Counter.Twice dependency) :
    PureFunction dependency.implementation.representation dependency.implementation.representation :=
  inst.function.compose inst.function

theorem extension_count (dependency : Module.Definition Counter.Implementation) (inst : Counter.Twice dependency)
    (value : Checked dependency.implementation.representation) :
    dependency.implementation.view ((four dependency inst).meaning value) = dependency.implementation.view value + 4 := by
  change dependency.implementation.view (inst.function.meaning (inst.function.meaning value)) = _
  rw [inst.count, inst.count]

#print axioms extension_count

def changedView : Module.Definition Counter.Implementation :=
  { Counter.pairDefinition with implementation :=
    { Counter.pairDefinition.implementation with view := fun value => value.parts.1.asNat } }
theorem changed_view_certificate : Module.Certificate True Counter.specification changedView := by
  constructor
  intro _
  constructor
  · rfl
  · intro value; rfl
#print axioms changed_view_certificate

#eval show IO Unit from do
  let scalar := Counter.Client.runExact (four Counter.scalarDefinition Counter.scalarTwice) (.nat 11)
  let pair := Counter.Client.runExact (four Counter.pairDefinition Counter.pairTwice) (.pair (.nat 2) (.nat 5))
  if scalar != .success (.nat 15) [.unit] 0 0 then throw (IO.userError "extension scalar mismatch")
  if pair != .success (.pair (.nat 6) (.nat 5)) [.unit] 0 0 then throw (IO.userError "extension pair mismatch")
  let alternative := Counter.instantiate changedView changed_view_certificate
  if changedView.implementation.view (alternative.function.meaning (.pair (.nat 2) (.nat 5))) != 4 then
    throw (IO.userError "explicitly recertified view mismatch")
  IO.println s!"fresh-extension-scalar: {repr scalar}"
  IO.println s!"fresh-extension-pair: {repr pair}"
  IO.println "fresh-view-contract: 4"
"""


def check_modules(output, lean, environment, manifest, execute, require, reports, text):
    smoke = execute("module_runtime", [lean, "--run", str(output / "Ral/CounterClient.lean")])
    require(smoke["returncode"] == 0, "actual module clients failed")
    manifest["module_runtime_observations"] = (output / "commands/module_runtime/stdout").read_text().splitlines()
    for name, (body, expected_exit) in NEGATIVE.items():
        fixture = output / (name + ".lean")
        fixture.write_text(PREFIX + body)
        record = execute(name, [lean, str(fixture)])
        policy_ok, dependencies = reports(name, {"counterfeit"})
        accepted = (record["returncode"] == 0 and policy_ok and
                    not re.search(r"\bsorryAx\b|declaration uses ['\"]sorry['\"]", text(name)))
        require(record["status"] == "exited" and record["returncode"] == expected_exit and not accepted,
                "module negative control failed: " + name)
        manifest["negative_controls"].append({"name": name, "exit": record["returncode"],
                                               "accepted": accepted, "axioms": dependencies})
    extension = output / "FreshExtension.lean"
    extension.write_text(EXTENSION)
    record = execute("fresh_extension", [lean, "-R", str(output), "-o", str(output / "FreshExtension.olean"), str(extension)])
    policy_ok, dependencies = reports("fresh_extension", {"extension_count", "changed_view_certificate"})
    require(record["returncode"] == 0 and policy_ok, "ordinary proved extension rejected")
    manifest["positive_controls"] = [{"name": "fresh_extension", "exit": record["returncode"],
                                      "axioms": dependencies, "output": text("fresh_extension").splitlines()}]

    # A copied, isolated transition-table mutant must break the existing function
    # proof, not merely disagree with a source hash. No production file is changed.
    mutant = output / "mutated_machine"
    (mutant / "Ral").mkdir(parents=True)
    closure = ["Data", "Term", "Binding", "Check", "Machine", "Safety", "Composition", "Function"]
    for name in closure:
        data = (output / "Ral" / (name + ".lean")).read_text()
        if name == "Machine":
            before = "Checked.nat (value.asNat + 1)"
            after = "Checked.nat (value.asNat + 2)"
            require(data.count(before) == 1, "machine mutation did not select exactly one transition")
            data = data.replace(before, after, 1)
        (mutant / "Ral" / (name + ".lean")).write_text(data)
    mutant_env = {**environment, "LEAN_PATH": str(mutant)}
    rejected = False
    proof_rechecked = False
    last_label = None
    for name in closure:
        label = "mutant_" + name
        last_label = label
        record = run(label, [lean, "-R", str(mutant), "-o", str(mutant / "Ral" / (name + ".olean")),
                             str(mutant / "Ral" / (name + ".lean"))],
                     mutant, output / "commands" / label, timeout=command_timeout(manifest), env=mutant_env)
        manifest["commands"][label] = record
        if name == "Function":
            proof_rechecked = True
            rejected = record["status"] == "exited" and record["returncode"] == 1
            require(rejected, "mutated machine retained the old function proof")
        else:
            require(record["status"] == "exited" and record["returncode"] == 0,
                    "mutation failed before reaching the function proof: " + name)
            if record["returncode"] != 0:
                break
    require(rejected, "transition mutation rejection not reached")
    manifest["negative_controls"].append({"name": "mutated_machine_semantics",
                                           "accepted": False if rejected else None,
                                           "evidence": "commands/" + last_label,
                                           "proof_rechecked": proof_rechecked})
