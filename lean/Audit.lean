import Admission
import Lean

/-! Diagnostic only. Nothing in the proof imports this file. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext,`Classical.choice,`Quot.sound]
  let mut n := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if (`Admission).isPrefixOf m then
      IO.println s!"MODULE {m}"
      for name in md.constNames.qsort Name.lt do
        let deps ← collectAxioms name
        for k in deps do
          unless allowed.contains k do
            throwError "{name} uses {k}"
        IO.println s!"DECL {name} {deps.qsort Name.lt}"
        n := n+1
  IO.println s!"TOTAL {n}"

open Admission Admission.Game
#check horizon_iff
#check Live.normalize
#check Normal.contract
#check Root.scale_bound
#check Root.mark_mono_step
#check Root.convex
#check Root.spine_buy
#check finite_table_iff
#check finite_thresholds
#check optimal_finite
#check optimum_isLeast
#check endpoint_isGreatest
#check factor_iff
#check span_iff
#check factor_le
#check endpoint_ge
#check optimal_at_endpoint
#check obstruction
#check rational_span
#check algebraic_optimum
#check Achievable.field_table
#check five_witness
#check five_iff
#check five_price_iff
#print axioms Admission.Game.finite_thresholds
#print axioms Admission.Game.finite_table_iff
#print axioms Admission.Game.obstruction
#print axioms Admission.Game.algebraic_optimum
#print axioms Admission.Game.rational_span
#print axioms Admission.Game.Achievable.field_table
#print axioms Admission.Game.five_witness
#print axioms Admission.Game.five_iff
#print axioms Admission.Game.five_price_iff
#check five_states
#check five_device
#check five_bits
#print axioms Admission.Game.five_states
#print axioms Admission.Game.five_bits
#check Four.Solution.witness
#check Four.four_exact
#check Four.degree_five
#print axioms Admission.Game.Four.Solution.witness
#print axioms Admission.Game.Four.four_exact
#print axioms Admission.Game.Four.degree_five
#check UniformTests
#check budget_iff
#check supply_tests
#check limited
#check supply_limits
#print axioms Admission.Game.supply_tests
#print axioms Admission.Game.supply_limits
#check ProofRows.degree
#check degree_bound
#check finite_tests
#check piecewise_rational
#print axioms Admission.Game.ProofRows.degree
#print axioms Admission.Game.degree_bound
#print axioms Admission.Game.finite_tests
#print axioms Admission.Game.piecewise_rational
#check ProofRows.degree_of_span
#print priceRanks
#check exact_price_rank
#print axioms Admission.Game.ProofRows.degree_of_span
#print axioms Admission.Game.exact_price_rank
#check Admission.Protocol.paper_iff
#check Admission.Protocol.paper_to_machine
#check Admission.Protocol.paper_to_table
#print axioms Admission.Protocol.paper_iff
#print axioms Admission.Protocol.paper_to_machine
#check ProofRows.degree_le_dimension
#check attained_dimension
#print axioms Admission.Game.ProofRows.degree_le_dimension
#print axioms Admission.Game.attained_dimension
