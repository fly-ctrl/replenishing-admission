import Admission.Transfer

/-! Existence and exact boundaries. No choice of an infinite strategy
    is made by a limiting argument on its actions. -/
namespace Admission.Game
variable {g h : Game}

def surplus (g : Game) (n : ℕ) : Row := fun x => ((x-n:ℕ):ℝ)*g.D

theorem surplus_live (g : Game) (a : g.D ≤ g.a) (n : ℕ) :
    g.Live n (g.surplus n) := by
  have nn (m : ℕ) : g.Nonneg (g.surplus m) :=
    fun _ _ => mul_nonneg (Nat.cast_nonneg _) g.dpos.le
  intro k
  induction k generalizing n with
  | zero => exact nn n
  | succ k ih =>
    refine ⟨nn n, (ih _).mono ?_, ?_⟩
    · intro x hx
      have e : x-g.refill n ≤ x-1-n := by unfold refill; omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast e) g.dpos.le
    intro p hp
    by_cases h : 0 < n
    · refine .inr ⟨h,(ih _).mono ?_⟩
      intro x _
      have f : ((x-(n-1):ℕ):ℝ) ≤ ((x-n:ℕ):ℝ)+1 := by
        exact_mod_cast (show x-(n-1) ≤ x-n+1 by omega)
      have e := mul_le_mul_of_nonneg_right f g.dpos.le
      have t : g.D ≤ g.a*p := a.trans (le_mul_of_one_le_right g.apos.le hp.1)
      simp only [pay,plus,skip,surplus]
      split
      · rw [← min_add_add_right,show x-(n-1) = x+1-n by omega]
        rw [show x-(n-1) = x+1-n by omega] at e
        exact le_min (by linarith) (by linarith [hp.2])
      · linarith
    · left
      have z : g.Slope (g.surplus n) g.D := by
        intro x _
        simp only [show n = 0 by omega, surplus, Nat.sub_zero,Nat.cast_add,Nat.cast_one]
        linarith
      rw [z.skip_eq hp.2]
      exact ih _

theorem greedy (g : Game) (e : g.D ≤ g.a) : g.Achievable := by
  apply (horizon_iff g).mpr
  apply (g.surplus_live e g.B).mono
  intro x hx
  simp [surplus,flat,Nat.sub_eq_zero_of_le hx]

def factors (g : Game) : Set ℝ :=
  {r | ∃ h : Game, h.B = g.B ∧ h.D = g.D ∧ h.a = r ∧ h.Achievable}
def spans (g : Game) : Set ℝ :=
  {d | ∃ h : Game, h.B = g.B ∧ h.a = g.a ∧ h.D = d ∧ h.Achievable}

noncomputable def optimum (g : Game) : ℝ := sInf g.factors
noncomputable def endpoint (g : Game) : ℝ := sSup g.spans

theorem opt_bounds (g : Game) : 1 ≤ g.optimum ∧ g.optimum ≤ g.D := by
  let w : Game := {g with a := g.D, ratio := g.upper}
  have h : g.D ∈ g.factors := ⟨w,rfl,rfl,rfl,w.greedy le_rfl⟩
  have b : 1 ∈ lowerBounds g.factors := by
    rintro _ ⟨u,_,_,rfl,_⟩
    exact u.ratio
  exact ⟨le_csInf ⟨_,h⟩ b, csInf_le ⟨_,b⟩ h⟩

theorem endpoint_bounds (g : Game) : g.a ≤ g.endpoint ∧ g.endpoint ≤ g.scale^(g.B+1) := by
  let w : Game := {g with D := g.a, upper := g.ratio}
  have h : g.a ∈ g.spans := ⟨w,rfl,rfl,rfl,w.greedy le_rfl⟩
  have b : g.scale^(g.B+1) ∈ upperBounds g.spans := by
    rintro _ ⟨u,b,a,rfl,v⟩
    simpa only [scale,b,a] using v.root.scale_bound
  exact ⟨le_csSup ⟨_,b⟩ h, csSup_le ⟨_,h⟩ b⟩

theorem optimum_isLeast (g : Game) : IsLeast g.factors g.optimum := by
  let w : Game := {g with a := g.optimum, ratio := g.opt_bounds.1}
  have b : BddBelow g.factors := by
    refine ⟨1,?_⟩
    rintro _ ⟨h,_,_,rfl,_⟩
    exact h.ratio
  refine ⟨⟨w,rfl,rfl,rfl,w.closed_factor ?_⟩, fun _ hm => csInf_le b hm⟩
  intro δ d
  let u : Game := {g with a := g.D, ratio := g.upper}
  have ne : g.factors.Nonempty := ⟨_, u,rfl,rfl,rfl,u.greedy le_rfl⟩
  obtain ⟨x,⟨v,bv,dv,av,r⟩,p⟩ := exists_lt_of_csInf_lt ne
      (show g.optimum < g.optimum + δ by linarith)
  exact ⟨v,bv,dv,av.le.trans p.le,r⟩

theorem endpoint_isGreatest (g : Game) : IsGreatest g.spans g.endpoint := by
  have r := g.endpoint_bounds.1
  let w : Game := {g with D := g.endpoint, upper := g.ratio.trans r}
  have b : BddAbove g.spans := by
    refine ⟨g.scale^(g.B+1),?_⟩
    rintro _ ⟨h,b,a,rfl,v⟩
    simpa only [scale,b,a] using v.root.scale_bound
  refine ⟨⟨w,rfl,rfl,rfl,w.closed_factor ?_⟩, fun _ hm => le_csSup b hm⟩
  intro δ d
  let u : Game := {g with D := g.a, upper := g.ratio}
  have ne : g.spans.Nonempty := ⟨_,u,rfl,rfl,rfl,u.greedy le_rfl⟩
  have e : g.endpoint*g.a/(g.a+δ) < g.endpoint := by
    apply (div_lt_iff₀ (add_pos g.apos d)).mpr
    nlinarith [g.apos]
  obtain ⟨x,⟨v,bv,av,dv,s⟩,p⟩ := exists_lt_of_lt_csSup ne e
  let y : Game := {w with a := g.a+δ, ratio := by linarith [g.ratio]}
  refine ⟨y,bv.symm.trans bv,rfl,le_rfl, s.stretch bv.symm ?_ ?_⟩
  · change v.a ≤ g.a+δ
    linarith
  · change g.endpoint*v.a ≤ v.D*(g.a+δ)
    rw [av,dv]
    exact ((div_lt_iff₀ (add_pos g.apos d)).mp p).le

theorem factor_iff (g : Game) : g.Achievable ↔ g.optimum ≤ g.a := by
  refine ⟨fun h => g.optimum_isLeast.2 ⟨g,rfl,rfl,rfl,h⟩, fun a => ?_⟩
  obtain ⟨h,b,d,e,u⟩ := g.optimum_isLeast.1
  exact u.stretch b.symm (e.le.trans a) (by rw [d,e]; exact mul_le_mul_of_nonneg_left a g.dpos.le)

theorem span_iff (g : Game) : g.Achievable ↔ g.D ≤ g.endpoint := by
  refine ⟨fun h => g.endpoint_isGreatest.2 ⟨g,rfl,rfl,rfl,h⟩, fun d => ?_⟩
  obtain ⟨h,b,a,e,u⟩ := g.endpoint_isGreatest.1
  exact u.stretch b.symm a.le (by rw [a,e]; exact mul_le_mul_of_nonneg_right d g.apos.le)

end Admission.Game
