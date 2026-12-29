import Admission.Safety

/-! Passing from arbitrary causal policies to the common row conditions. -/
namespace Admission.Game
variable {g : Game} {n : ℕ} {P : Row} {f : Policy} {p : ℝ}

theorem Bounds.nn (h : g.Bounds n P f) : g.Nonneg P := by
  intro x hx
  simpa only [offline, online, mul_zero, add_zero] using h x hx [] trivial

theorem Bounds.fill (h : g.Bounds n P f) :
    g.Bounds (g.refill n) (topup P) (after f .fill) := by
  intro x hx w hw
  have e := h (x-1) (by omega) (.fill :: w) hw
  simp only [offline, online] at e
  exact le_trans (g.offline_mono (x := x) (y := g.refill (x-1))
    (by unfold refill; omega) hw) e

private theorem bid_trans (h : g.Bounds n P f) (hp : g.Price p)
    (n' : ℕ) (c : ℝ)
    (eq : ∀ w z, g.online n f (.bid p z :: w) =
       c + g.online n' (after f (.bid p)) w) :
    g.Bounds n' (plus (g.skip P p) (g.a * c)) (after f (.bid p)) := by
  intro x hx w hw
  have e := h x hx (.bid p false :: w) ⟨hp, hw⟩
  rw [eq] at e
  simp only [offline, Bool.false_eq_true, false_and, ↓reduceIte] at e
  simp only [plus, Game.skip]
  split
  · rename_i hlt
    have d := h (x+1) (by omega) (.bid p true :: w) ⟨hp, hw⟩
    rw [eq] at d
    simp only [offline, Nat.zero_lt_succ, and_self, ↓reduceIte, Nat.add_sub_cancel] at d
    rcases le_total (P x) (P (x+1)-p) with v | v
    · rw [min_eq_left v]
      linarith
    · rw [min_eq_right v]
      linarith
  · linarith

theorem Bounds.move (h : g.Bounds n P f) (hp : g.Price p) :
    g.Bounds n (g.skip P p) (after f (.bid p)) ∨
    (0 < n ∧ g.Bounds (n-1) (g.pay P p) (after f (.bid p))) := by
  by_cases e : f [] p = true ∧ 0 < n
  · exact .inr ⟨e.2, bid_trans h hp (n-1) p (by intros; simp only [online, if_pos e])⟩
  have t := bid_trans h hp n 0 (by intros; simp only [online, if_neg e, zero_add])
  have z : plus (g.skip P p) (g.a * 0) = g.skip P p := by
    funext x
    simp [plus]
  rw [z] at t
  exact .inl t

theorem Bounds.live (h : g.Bounds n P f) : g.Live n P := by
  intro k
  induction k generalizing n P f with
  | zero => exact h.nn
  | succ k ih =>
    rw [Ok]
    refine ⟨h.nn, ih h.fill, ?_⟩
    intro p hp
    exact (h.move hp).imp (fun r => ih r) (fun r => ⟨r.1, ih r.2⟩)

theorem Achievable.root (h : g.Achievable) : g.Root := by
  obtain ⟨_,f⟩ := h
  exact (g.root_bounds f).live

end Admission.Game
