import Admission.Optimal
import Admission.Regular
import Admission.Adjust

/-! Exact boundary arithmetic without an appeal to real quantifier elimination. -/
namespace Admission.Game
open Param Filter Topology

theorem rational_span (g : Game) (a : ∃ q : ℚ, (q:ℝ) = g.a) :
    ∃ q : ℚ, (q:ℝ) = g.endpoint := by
  by_contra fail
  obtain ⟨v,b,c,d,w⟩ := g.endpoint_isGreatest.1
  let r := affineFamily fail
  have rd : r.rhs (fun t => t) := show RatAffine _ from ⟨1,0,by simp⟩
  have ra : r.coef (fun _ => g.a) := by
    obtain ⟨q,e⟩ := a
    exact ⟨q,by rw [e]⟩
  have z := w.nearby rd ra d.symm c.symm
  obtain ⟨l,u,hlu,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp z
  obtain ⟨t,lo,hi⟩ := exists_between hlu.2
  let y : Game := {v with D := t, upper := (v.upper.trans d.le).trans lo.le}
  have m : y.Achievable := s (show t ∈ Set.Ioo l u from ⟨hlu.1.trans lo,hi⟩) y rfl rfl c
  exact lo.not_ge (g.endpoint_isGreatest.2 ⟨y,b,c,rfl,m⟩)

theorem algebraic_optimum (g : Game) (d : ∃ q : ℚ, (q:ℝ) = g.D) :
    IsAlgebraic ℚ g.optimum := by
  by_contra fail
  obtain ⟨v,b,c,a,w⟩ := g.optimum_isLeast.1
  let r := polyFamily fail
  have rd : r.rhs (fun _ => g.D) := by
    obtain ⟨q,e⟩ := d
    exact RatConst.poly ⟨q,by rw [e]⟩
  have ra : r.coef (fun t => t) := RatPoly.id
  have gt : 1 < g.optimum := by
    rcases lt_or_eq_of_le g.opt_bounds.1 with ht | ht
    · exact ht
    exact False.elim (fail ⟨Polynomial.X - Polynomial.C (1:ℚ),
      Polynomial.X_sub_C_ne_zero (1:ℚ),by simp [ht.symm]⟩)
  have z := w.nearby rd ra c.symm a.symm
  obtain ⟨l,u,hlu,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp z
  obtain ⟨t,lo,hi⟩ := exists_between (max_lt gt hlu.1)
  let y : Game := {v with a := t, ratio := ((max_lt_iff.mp lo).1).le}
  have m : y.Achievable := s (show t ∈ Set.Ioo l u from
    ⟨(max_lt_iff.mp lo).2,hi.trans hlu.2⟩) y rfl c rfl
  exact hi.not_ge (g.optimum_isLeast.2 ⟨y,b,c,rfl,m⟩)

end Admission.Game
