import Admission.Optimal

/-! Quantitative bounds on the two value functions. -/
namespace Admission.Game
variable {g h : Game}

theorem factor_le (e : h.B = g.B) (r : g.D ≤ h.D) :
    g.optimum ≤ h.optimum ∧ h.optimum * g.D ≤ g.optimum * h.D := by
  obtain ⟨u,b,d,a,w⟩ := g.optimum_isLeast.1
  obtain ⟨v,c,f,q,z⟩ := h.optimum_isLeast.1
  let s : Game := {g with a := v.a, ratio := v.ratio}
  have st : s.D*v.a ≤ v.D*s.a := by
    change g.D*v.a ≤ v.D*v.a
    rw [f]
    exact mul_le_mul_of_nonneg_right r v.apos.le
  have first := g.optimum_isLeast.2 ⟨s,rfl,rfl,q,z.stretch (c.trans e).symm le_rfl st⟩
  have m : u.a ≤ u.a*h.D/g.D := by
    exact (le_div_iff₀ g.dpos).mpr (mul_le_mul_of_nonneg_left r u.apos.le)
  let t : Game := {h with a := u.a*h.D/g.D, ratio := u.ratio.trans m}
  have tu : t.D*u.a ≤ u.D*t.a := by
    change h.D*u.a ≤ u.D*(u.a*h.D/g.D)
    rw [d,mul_div_cancel₀ _ g.dpos.ne',mul_comm]
  have second : h.optimum ≤ u.a*h.D/g.D :=
    h.optimum_isLeast.2 ⟨t,rfl,rfl,rfl,w.stretch (e.trans b.symm) m tu⟩
  rw [a] at second
  exact ⟨first,(le_div_iff₀ g.dpos).mp second⟩

theorem endpoint_ge (e : h.B = g.B) (r : g.a ≤ h.a) :
    g.endpoint*h.a ≤ h.endpoint*g.a := by
  obtain ⟨u,b,a,d,w⟩ := g.endpoint_isGreatest.1
  have m : u.D ≤ u.D*h.a/g.a :=
    (le_div_iff₀ g.apos).mpr (mul_le_mul_of_nonneg_left r u.dpos.le)
  let s : Game := {h with D := u.D*h.a/g.a, upper := u.upper.trans m}
  have su : s.D*u.a ≤ u.D*s.a := by
    change u.D*h.a/g.a*u.a ≤ u.D*h.a
    rw [a,div_mul_cancel₀ _ g.apos.ne']
  have hh : u.D*h.a/g.a ≤ h.endpoint :=
    h.endpoint_isGreatest.2 ⟨s,rfl,rfl,rfl,w.stretch (e.trans b.symm) (a.le.trans r) su⟩
  rw [d] at hh
  exact (div_le_iff₀ g.apos).mp hh

theorem optimal_at_endpoint (w : g.endpoint = g.D) : g.optimum = g.a := by
  have u := g.factor_iff.mp (g.span_iff.mpr w.ge)
  obtain ⟨v,b,d,a,z⟩ := g.optimum_isLeast.1
  have q := endpoint_ge b.symm (a.le.trans u)
  rw [w,a] at q
  have p := v.span_iff.mp z
  rw [d] at p
  exact le_antisymm u (le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right p g.apos.le).trans q) g.dpos)

theorem optimal_finite (g : Game) :
    ∃ h : Game, h.B = g.B ∧ h.D = g.D ∧ h.a = g.optimum ∧ h.Implemented := by
  obtain ⟨h,b,d,a,z⟩ := g.optimum_isLeast.1
  exact ⟨h,b,d,a,h.history_to_finite.mp z⟩

end Admission.Game
