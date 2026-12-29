import Admission.Spine

/-! Bounds propagated along alternating refills and acceptances.
    No assumption on the form or memory of the original online player. -/
namespace Admission.Game
variable {g : Game} {j : ℕ} {s t : ℝ} {P : Row}

theorem Slope.segment (h : g.Slope P t) (b : j ≤ g.B) :
    P 0 + (j:ℝ)*t ≤ P j := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    linarith [ih (by omega), h j b]

theorem Normal.restrict (h : g.Normal j P t Q) {p : ℝ}
    (lp : 1 ≤ p) (u : P 1 ≤ p) : t ≤ p := by
  by_contra! d
  linarith [h.live.nn 0 (Nat.zero_le _), h.smaller 1 g.cap, h.floor (lp.trans_lt d) 0 g.cap]

/-- At stock one, keep upper bounds on the tail of a viable row. -/
def Region (g : Game) (j : ℕ) (s : ℝ) : Prop :=
  ∃ P, g.Live 1 P ∧ g.Rise P ∧ ∀ x, j ≤ x → x ≤ g.B →
    P x ≤ g.cost 0 - ((g.B:ℝ) + (j:ℝ) - (x:ℝ))*g.D + g.a*s

theorem Root.start_region (w : g.Root) : g.Region 1 0 := by
  have e := (w.as_roof (Nat.zero_le _) (.inr rfl)).fill
  have f : g.refill 0 = 1 := min_eq_right g.cap
  rw [f, mark, if_pos rfl] at e
  refine ⟨_,e,(g.roof_rise _ ⟨g.upper,le_rfl⟩).topup,?_⟩
  intro x lx _
  simp only [topup, roof, Nat.cast_sub lx, Nat.cast_one]
  apply le_of_eq
  ring

theorem Region.last (r : g.Region j s) (b : j ≤ g.B) :
    g.cost 1 ≤ g.cost 0 - (j:ℝ)*g.D + g.a*s := by
  obtain ⟨P,v,h,e⟩ := r
  linarith [v.last h,e _ b le_rfl]

theorem Region.push (r : g.Region j s) (b : j ≤ g.B) (c : 2 ≤ g.B)
    (l p : ℝ) (hl : 1 < l) (bill : g.a*(s+l) ≤ (j:ℝ)*g.D)
    (lp : 1 ≤ p) (u : g.cost 0 - (g.B:ℝ)*g.D + g.a*s - (j:ℝ)*l ≤ p) :
    g.Region (j+1) (s+p) := by
  obtain ⟨P,v,h,e⟩ := r
  obtain ⟨t,Q,m⟩ := v.normalize h
  have lo : l ≤ t := by
    have d := m.cost_buy one_pos
    rw [Nat.sub_self] at d
    apply le_of_mul_le_mul_left _ g.apos
    linarith [e _ b le_rfl]
  have small : topup Q 1 ≤ p := by
    change Q 0 ≤ p
    have k : (0:ℝ) ≤ j := by positivity
    linarith [mul_le_mul_of_nonneg_left lo k, e j le_rfl b,
      m.smaller _ b, (m.floor (hl.trans_le lo)).segment b]
  have child := m.live.fill
  rw [show g.refill 1 = 2 from min_eq_right c] at child
  obtain ⟨q,R,f⟩ := child.normalize m.rise.topup
  have ub := f.restrict lp small
  refine ⟨_, f.afford (by decide),m.rise.topup.plus _,?_⟩
  intro x lx hx
  have b' : x-1 ≤ g.B := by omega
  have a := (m.smaller _ b').trans (e (x-1) (by omega) b')
  have dx : 1 ≤ x := by omega
  simp only [plus,topup, Nat.cast_add, Nat.cast_sub dx, Nat.cast_one] at a ⊢
  linarith [mul_le_mul_of_nonneg_left ub g.apos.le]

end Admission.Game
