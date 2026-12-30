import Sparse.Main
import Sparse.Campaign28.Residual
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Sparse).isPrefixOf mod do continue
    modules := modules + 1
    for info in data.constants do
      if let .axiomInfo _ := info then
        throwError "Unexpected assumption {info.name}"
      if let .thmInfo thm := info then
        proofs := proofs + 1
        for ax in ← collectAxioms thm.name do
          unless allowed.contains ax do
            throwError "{thm.name} depends on {ax}"
  unless modules == 34 do
    throwError "Expected 34 project modules, found {modules}"
  logInfo m!"Checked {proofs} theorem constants (including generated proofs) in {modules} modules"

#print axioms SparseHalf.erdos_128_of_asymptotic
#print axioms SparseHalf.pentagon
#print axioms SparseHalf.petersen
#print axioms SparseHalf.Slice.price
#print axioms SparseHalf.dichotomy
#print axioms SparseHalf.large_independent
#print axioms SparseHalf.petersen_colouring
#print axioms SparseHalf.pentagon_colouring
#print axioms SparseHalf.Local.near_petersen
#print axioms SparseHalf.Local.near_pentagon
#print axioms SparseHalf.Local.error_bound
#print axioms SparseHalf.Dark.Cycle.twins
#print axioms SparseHalf.Dark.extract
#print axioms SparseHalf.Dark.Copy.complete
#print axioms SparseHalf.Dark.Copy.balanced
#print axioms SparseHalf.Dark.caseB_minimum_degree
#print axioms SparseHalf.TwoStep.pair
#print axioms SparseHalf.TwoStep.at_maximum
#print axioms SparseHalf.TwoStep.no_pentagon
#print axioms SparseHalf.Dark.directed_gap
#print axioms SparseHalf.Penta.stability
#print axioms SparseHalf.Penta.pentagon_core
#print axioms SparseHalf.Dual.reject
#print axioms SparseHalf.Dual.impossible
#print axioms SparseHalf.Threshold.twins
#print axioms SparseHalf.Threshold.clebsch
#print axioms SparseHalf.Threshold.caseB
#print axioms SparseHalf.Threshold.directed
#print axioms SparseHalf.Flat.flat
#print axioms SparseHalf.Flat.dominating
#print axioms SparseHalf.Threshold.tradeoff
#print axioms SparseHalf.Thin.step
#print axioms SparseHalf.Thin.window
#print axioms SparseHalf.Thin.sparse
#print axioms SparseHalf.sos_inputs
#print axioms SparseHalf.residual_of_maximal
#print axioms SparseHalf.erdos_128_of_residual
