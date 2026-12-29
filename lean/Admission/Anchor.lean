import Admission.Cost

/-! One restart row at each online balance, including the low-price plateau. -/
namespace Admission.Game
variable (g : Game)
def low (c : ℝ) : Row := fun x => max 0 (c - ((g.B:ℝ) - x))

variable {g} {n k : ℕ} {c : ℝ}

theorem low_mono (g : Game) {c d : ℝ} (h : c ≤ d) : g.Below (g.low c) (g.low d) :=
  fun _ _ => max_le_max le_rfl (sub_le_sub h le_rfl)
theorem low_nonneg (g : Game) (c : ℝ) : g.Nonneg (g.low c) :=
  fun _ _ => le_max_left _ _

theorem low_fill (g : Game) (c : ℝ) : g.Below (g.low (c-g.a)) (topup (g.low c)) := by
  intro x _
  unfold low topup
  apply max_le_max le_rfl
  have b : (x:ℝ) ≤ ((x-1:ℕ):ℝ) + 1 := by exact_mod_cast (show x ≤ x-1+1 by omega)
  linarith [g.ratio]

theorem low_buy (g : Game) (c : ℝ) : g.Below (g.low c) (g.pay (g.low (c-g.a)) 1) := by
  intro x _
  have e (y : ℕ) := le_max_right (0:ℝ) (c-g.a - ((g.B:ℝ) - (y:ℝ)))
  have f (y : ℕ) := le_max_left (0:ℝ) (c-g.a - ((g.B:ℝ) - (y:ℝ)))
  simp only [low, pay, plus, skip, mul_one]
  split
  · rw [← min_add_add_right]
    apply le_min
    · exact max_le (by linarith [f x, g.ratio]) (by linarith [e x])
    · apply max_le
      · linarith [f (x+1), g.ratio]
      · have d := e (x+1)
        push_cast at d ⊢
        linarith
  · exact max_le (by linarith [f x,g.ratio]) (by linarith [e x])

theorem Root.low_next (w : g.Root) (b : n+1 ≤ g.B) (u : g.Ok k n (g.low c)) :
    g.Ok k (n+1) (g.low (c-g.a)) := by
  induction k generalizing n c with
  | zero => exact g.low_nonneg _
  | succ k ih =>
    have prev := ih b u.shorten
    refine Ok.threshold (t := 1) (g.low_nonneg _) ⟨le_rfl,g.upper⟩ (Nat.succ_pos _)
      (fun e => False.elim (lt_irrefl _ e)) ?_ ?_ prev
    · by_cases full : g.B ≤ n+2
      · rw [refill, min_eq_left full]
        exact (w k).mono (fun x _ => le_max_left _ _)
      rw [refill, min_eq_right (by omega)]
      exact (ih (by omega) prev).mono (g.low_fill _)
    · exact u.shorten.mono (g.low_buy _)

theorem Root.low_anchor (w : g.Root) (b : n ≤ g.B) :
    g.Below (g.anchor n) (g.low (g.cost n)) := by
  intro x hx
  unfold low anchor roof
  apply max_le_max le_rfl
  have e : (x:ℝ) ≤ g.B := by exact_mod_cast hx
  nlinarith [(w.mark_price b).1]

theorem Root.anchor_live (w : g.Root) (b : n ≤ g.B) : g.Live n (g.anchor n) := by
  induction n with
  | zero => exact w.high_anchor b (.inr rfl)
  | succ n ih =>
    rcases lt_or_ge 1 (g.mark (n+1)) with h | h
    · exact w.high_anchor b (.inl h)
    have e := (ih (by omega)).mono (w.low_anchor (by omega))
    have r : g.cost n - g.a ≤ g.cost (n+1) := by
      have p := g.cost_step (n := n+1) (Nat.succ_pos _)
      rw [Nat.add_sub_cancel] at p
      nlinarith [g.apos]
    have m : g.mark (n+1) = 1 := le_antisymm h (w.mark_price b).1
    intro k
    apply (w.low_next b (e k)).mono
    intro x _
    simp only [anchor, roof, low, m, mul_one]
    exact max_le_max le_rfl (sub_le_sub r le_rfl)

theorem Root.anchor_rise (w : g.Root) (b : n ≤ g.B) : g.Rise (g.anchor n) := by
  intro x _
  simp only [anchor, roof, Nat.cast_add, Nat.cast_one]
  exact max_le_max le_rfl (by linarith [(w.mark_price b).1])

theorem Root.anchor_upper (w : g.Root) (b : n ≤ g.B) : g.Upper (g.anchor n) (g.mark n) := by
  intro x _
  have h := (w.mark_price b).1
  have u := le_max_left (0:ℝ) (g.roof (g.cost n) (g.mark n) x)
  have v := le_max_right (0:ℝ) (g.roof (g.cost n) (g.mark n) x)
  simp only [anchor, roof, Nat.cast_add, Nat.cast_one] at *
  exact max_le (by linarith) (by linarith)

theorem Root.anchor_full (w : g.Root) : g.Below (g.anchor g.B) (flat 0) := by
  intro x hx
  simp only [anchor, roof, w.cost_full, flat]
  have h : (x:ℝ) ≤ g.B := by exact_mod_cast hx
  exact max_le le_rfl (by nlinarith [(w.mark_price le_rfl).1])

end Admission.Game
