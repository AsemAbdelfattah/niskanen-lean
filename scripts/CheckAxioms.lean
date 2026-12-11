import MathEcon.Niskanen

/-!
# Axiom check

Checks that every theorem in `MathEcon/Niskanen.lean` depends only on Lean's three standard
axioms: `propext`, `Classical.choice`, and `Quot.sound`. In particular, no theorem depends on
`sorryAx`, the axiom behind an unproved step. This is the check that `#print axioms` makes for
one theorem, run on all of them.

Run it from the top folder of the repository, after `lake build`:

    lake env lean scripts/CheckAxioms.lean

It reports how many theorems it checked, and it stops with an error if any theorem depends on
another axiom.

The file uses Lean's module system, so the proofs themselves are not visible here. Lean records
the axioms each theorem uses when it compiles the file, and `collectAxioms` reads that record.
Theorems that Lean generates on its own, such as the equation lemmas for a definition, are
skipped: the check covers the theorems written in the file.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `MathEcon.Niskanen
    | throwError "The module MathEcon.Niskanen is not loaded."
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut failures : Array MessageData := #[]
  for name in env.header.moduleData[idx]!.constNames do
    let some info := env.find? name | continue
    unless info matches .thmInfo _ do continue
    if name.isInternal then continue
    -- Only theorems written in the file have a source position.
    if (← findDeclarationRanges? name).isNone then continue
    let axioms ← collectAxioms name
    checked := checked + 1
    let other := axioms.filter (fun a => !standard.contains a)
    unless other.isEmpty do
      failures := failures.push m!"{name}: {other.toList}"
  if failures.isEmpty then
    logInfo m!"Checked {checked} theorems. Each depends only on propext, Classical.choice, \
      and Quot.sound."
  else
    throwError m!"Checked {checked} theorems. These fail:{indentD (MessageData.joinSep failures.toList Format.line)}"
