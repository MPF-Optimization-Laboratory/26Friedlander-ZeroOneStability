import StabilityRadius
import Lean.Util.CollectAxioms

/-!
# Full-project axiom audit

Prints the transitive axioms of every declaration in `StabilityRadius/Paper.lean`.
Each list must be a subset of `propext`, `Classical.choice` and `Quot.sound`.
The checks include every declaration by its owning project module, including support
definitions and private helpers. Every Lean source under `StabilityRadius/` must be
in the import closure. Source references to the option for skipping kernel type
checking are rejected.
Cited literature results are explicit hypotheses, not axioms.
Run `lake env lean Audit.lean`; this module is also a default Lake target.
-/

#print axioms StabilityRadius.Paper.lem_hamming_identities
#print axioms StabilityRadius.Paper.lem_hamming_identities_sphere
#print axioms StabilityRadius.Paper.lem_nonuniqueness_distance_formula
#print axioms StabilityRadius.Paper.lem_nonuniqueness_distance_radius
#print axioms StabilityRadius.Paper.lem_nonuniqueness_distance_adjacent
#print axioms StabilityRadius.Paper.lem_nonuniqueness_distance_weakSharp
#print axioms StabilityRadius.Paper.cor_gap_radius
#print axioms StabilityRadius.Paper.lem_margin_forms
#print axioms StabilityRadius.Paper.thm_probably_exact
#print axioms StabilityRadius.Paper.lem_margin_identity
#print axioms StabilityRadius.Paper.cor_random_base
#print axioms StabilityRadius.Paper.cor_random_base_gaussian
#print axioms StabilityRadius.Paper.cor_fixed_confidence_i
#print axioms StabilityRadius.Paper.cor_fixed_confidence_ii
#print axioms StabilityRadius.Paper.cor_safe_scale_bound
#print axioms StabilityRadius.Paper.cor_safe_scale_iff
#print axioms StabilityRadius.Paper.cor_extremal_base_i
#print axioms StabilityRadius.Paper.cor_extremal_base_ii_rate
#print axioms StabilityRadius.Paper.cor_extremal_base_ii_limit
#print axioms StabilityRadius.Paper.cor_extremal_base_ii_mean
#print axioms StabilityRadius.Paper.cor_near_neutral_bound
#print axioms StabilityRadius.Paper.cor_near_neutral_limit
#print axioms StabilityRadius.Paper.cor_near_neutral_mean

open Lean Elab Command in
/-- Reject every transitive axiom dependency outside the foundational allow-list. -/
def checkProjectAxioms (decl : Lean.Name) (axioms : Array Lean.Name) : CommandElabM Unit := do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in axioms do
    unless allowed.contains ax do
      throwError "{decl} depends on forbidden axiom {ax}"

open Lean Elab Command in
/-- Require all mathematical source modules to be imported, and reject references
in project source files to the option for skipping kernel type checking. -/
def checkProjectSources : CommandElabM Unit := do
  let source := System.FilePath.mk (← getFileName)
  let root ← liftIO <| IO.FS.realPath (source.parent.getD ".")
  let files ← liftIO <| (root / "StabilityRadius").walkDir
  let env ← getEnv
  let mut count : Nat := 0
  for file in files do
    if file.extension == some "lean" then
      let parts := file.withExtension "" |>.components.drop root.components.length
      let modName := parts.foldl Name.str Name.anonymous
      unless env.header.moduleNames.contains modName do
        throwError "Project source module {modName} is outside the audited import closure"
      count := count + 1
  let sources := files.push (root / "StabilityRadius.lean") |>.push (root / "Audit.lean")
  for file in sources do
    if file.extension == some "lean" then
      let contents ← liftIO <| IO.FS.readFile file
      if (contents.splitOn ("debug." ++ "skipKernelTC")).length > 1 then
        throwError "Project source {file} references the option for skipping kernel type checking"
  logInfo m!"Project source audit passed: {count} project modules in the import closure; \
    no references to the kernel-check skipping option."

open Lean Elab Command in
run_cmd do
  checkProjectSources
  let env ← getEnv
  let mut names : Array Name := #[]
  for (name, _) in env.constants.toList do
    let owner := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.header.mainModule
    if (`StabilityRadius).isPrefixOf owner || owner == `Audit then
      names := names.push name
  for name in names do
    checkProjectAxioms name (← Lean.collectAxioms name)
  logInfo m!"Project axiom audit passed: {names.size} declarations; \
    allowed: propext, Classical.choice, Quot.sound."
