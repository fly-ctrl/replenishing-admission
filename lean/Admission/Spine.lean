import Admission.Monotone

/-! All canonical acceptances can use one shared path. -/
namespace Admission.Game
variable {g : Game} {n : ℕ}

theorem low_price (g : Game) (e : g.mark n = 1) :
    g.anchor n = g.low (g.cost n) := by
  funext x
  simp only [anchor, e, low, roof, mul_one]

theorem Root.cost_low (w : g.Root) (b : n ≤ g.B) (p : 0 < n) :
    g.cost n ≤ max 0 (g.cost (n-1) - g.a) := by
  have le : n-1 ≤ g.B := by omega
  have prev := (w.anchor_live le).mono (w.low_anchor le)
  have v : g.Live n (g.low (g.cost (n-1)-g.a)) := by
    intro k
    have t := w.low_next (by omega) (prev k)
    rwa [show n-1+1=n by omega] at t
  have m : g.Rise (g.low (g.cost (n-1)-g.a)) := by
    intro x _
    simp only [low,Nat.cast_add,Nat.cast_one]
    exact max_le_max le_rfl (by linarith)
  simpa only [low, sub_self, sub_zero] using v.last m

theorem Root.cost_eq (w : g.Root) (b : n ≤ g.B) (p : 0 < n) :
    g.cost n = max 0 (g.cost (n-1) - g.a * g.mark n) := by
  apply le_antisymm
  · rcases lt_or_eq_of_le (w.mark_price b).1 with h | h
    · exact le_max_of_le_right (by linarith [g.mark_act p h])
    · rw [← h,mul_one]
      exact w.cost_low b p
  · exact max_le (w.cost_nn b) (by linarith [g.cost_step p])

theorem Root.cost_mono_step (w : g.Root) (b : n ≤ g.B) (p : 0 < n) :
    g.cost n ≤ g.cost (n-1) := by
  apply (w.cost_low b p).trans
  exact max_le (w.cost_nn (by omega)) (sub_le_self _ g.apos.le)

theorem Root.convex (w : g.Root) (b : n+1 ≤ g.B) (p : 0 < n) :
    2 * g.cost n ≤ g.cost (n-1) + g.cost (n+1) := by
  have m := w.mark_mono_step b (Nat.succ_pos _)
  have s := g.cost_step (n := n+1) (Nat.succ_pos _)
  rw [Nat.add_sub_cancel] at m s
  have e := w.cost_eq (n := n) (by omega) p
  rcases max_choice (0:ℝ) (g.cost (n-1) - g.a * g.mark n) with q | q
  · rw [q] at e
    linarith [w.cost_nn b,w.cost_nn (n := n-1) (by omega)]
  · rw [q] at e
    nlinarith [g.apos]

theorem Root.high_slope (w : g.Root) (b : n ≤ g.B) (hi : 1 < g.mark n ∨ n = 0) :
    g.Slope (g.anchor n) (g.mark n) := by
  intro x hx
  simp only [anchor, max_eq_right (w.roof_nonneg b hi x hx.le),
    max_eq_right (w.roof_nonneg b hi (x+1) hx)]
  exact g.roof_slope _ _ x hx

theorem Root.spine_buy (w : g.Root) (b : n ≤ g.B) (p : 0 < n) :
    g.Below (g.anchor (n-1)) (g.pay (g.anchor n) (g.mark n)) := by
  rcases lt_or_eq_of_le (w.mark_price b).1 with h | h
  · rw [(w.high_slope b (.inl h)).pay_eq]
    intro x hx
    have nn := (w.anchor_live b).nn x hx
    have e : (x:ℝ) ≤ g.B := by exact_mod_cast hx
    have s := le_max_right (0:ℝ) (g.roof (g.cost n) (g.mark n) x)
    simp only [plus, anchor, roof] at s nn ⊢
    exact max_le (add_nonneg nn (mul_nonneg g.apos.le (by linarith)))
      (by nlinarith [g.cost_step p,w.mark_mono_step b p])
  · rw [g.low_price h.symm, ← h]
    have r := g.cost_step p
    rw [← h,mul_one] at r
    apply (w.low_anchor (by omega)).trans
    apply (g.low_buy (g.cost (n-1))).trans
    exact ((g.low_mono (show g.cost (n-1) - g.a ≤ g.cost n by linarith)).skip 1).plus le_rfl

theorem Root.spine_fill_low (w : g.Root) (b : n < g.B) (h : g.mark n = 1) :
    g.Below (g.anchor (n+1)) (topup (g.anchor n)) := by
  rw [g.low_price h]
  apply (w.low_anchor b).trans
  have e := w.cost_low b (Nat.succ_pos n)
  rw [Nat.succ_sub_one] at e
  rcases le_total (g.cost n-g.a) 0 with v | v
  · rw [max_eq_left v] at e
    intro x hx
    have f : (x:ℝ) ≤ g.B := by exact_mod_cast hx
    simp only [low,topup]
    exact max_le (le_max_left _ _) (le_max_of_le_left (by linarith))
  · rw [max_eq_right v] at e
    exact (g.low_mono e).trans (g.low_fill _)

end Admission.Game
