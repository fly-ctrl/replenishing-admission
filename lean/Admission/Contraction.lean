import Admission.Anchor

/-! The contraction. If a high threshold were indispensable, a finite chain
of straight rows would make a strictly cheaper acceptance possible. -/
namespace Admission.Game
variable {g : Game} {P Q : Row} {n k : ℕ} {s h t : ℝ}

theorem roof_slope (g : Game) (s h : ℝ) : g.Slope (g.roof s h) h := by
  intro x _
  simp only [roof, Nat.cast_add, Nat.cast_one]
  linarith

theorem roof_pay (g : Game) (s h : ℝ) :
    g.pay (g.roof s h) h = g.roof (s+g.a*h) h := by
  rw [(g.roof_slope s h).pay_eq]
  funext x
  simp only [plus, roof]
  ring

theorem roof_fill (g : Game) (s : ℝ) (hp : g.Price h) :
    g.Below (g.roof s h) (topup (g.roof (s+g.a*h) h)) := by
  intro x _
  have e : (x:ℝ) ≤ ((x-1:ℕ):ℝ)+1 := by exact_mod_cast (show x ≤ x-1+1 by omega)
  simp only [topup,roof]
  nlinarith [g.ratio, hp.1]

/-- At a straight row, nonnegative credit, a sufficiently large last column
and the refill test suffice. The induction is on remaining events. -/
theorem Root.straight (w : g.Root) (b : n ≤ g.B) (hp : g.Price h)
    (nn : g.Nonneg (g.roof s h)) (d : g.cost n ≤ s)
    (f : g.Ok k (g.refill n) (topup (g.roof s h))) : g.Ok k n (g.roof s h) := by
  induction k generalizing n s with
  | zero => exact nn
  | succ k ih =>
    rcases le_or_gt h (g.mark n) with l | l
    · apply (w.anchor_live b _).mono
      intro x hx
      have r : (x:ℝ) ≤ g.B := by exact_mod_cast hx
      apply max_le (nn x hx)
      simp only [roof]
      nlinarith
    have hn : 0 < n := by
      by_contra! u
      have z : n = 0 := by omega
      rw [mark,if_pos z] at l
      exact l.not_ge hp.2
    have old := ih b nn d f.shorten
    apply Ok.threshold nn hp hn (fun _ => g.roof_slope s h) f.shorten _ old
    rw [roof_pay]
    apply ih (by omega)
    · intro x hx
      have e := nn x hx
      unfold roof at e ⊢
      linarith [mul_nonneg g.apos.le (show 0 ≤ h by linarith [hp.1])]
    · nlinarith [g.cost_step hn, g.apos]
    · rw [show g.refill (n-1) = n by unfold refill; omega]
      exact old.mono (g.roof_fill s hp)

/-- The old maximum h includes t. Either t is bounded by the balance mark
or it contracts by (B+1)/(B+a). -/
theorem Normal.contract (m : g.Normal n P t Q) (w : g.Root) (b : n ≤ g.B)
    (hp : g.Price h) (th : t ≤ h) (cap : g.Upper Q h) :
    t ≤ g.mark n ∨ ((g.B:ℝ)+g.a)*t ≤ ((g.B:ℝ)+1)*h := by
  by_contra! fail
  obtain ⟨mt, big⟩ := fail
  have hn : 0 < n := by
    by_contra! u
    have z : n = 0 := by omega
    rw [mark,if_pos z] at mt
    exact mt.not_ge m.price.2
  have low := (w.mark_price b).1
  have small : (h + g.B*(h-t))/g.a < t := (div_lt_iff₀ g.apos).mpr (by linarith)
  obtain ⟨u, l, ut⟩ := exists_between (max_lt mt small)
  obtain ⟨mu,lu⟩ := max_lt_iff.mp l
  have enough : h + g.B*(h-t) < g.a*u := by linarith [(div_lt_iff₀ g.apos).mp lu]
  let s := Q g.B + g.a*u
  have ds : g.cost (n-1) ≤ s := by
    dsimp [s]
    nlinarith [g.cost_step hn, m.live.last m.rise, g.apos]
  have up : g.Below (g.roof s h) (plus Q (g.a*u)) := by
    intro x hx
    have v := cap.bound hx
    simp only [roof, s, plus] at v ⊢
    linarith
  have dn : g.Below Q (topup (g.roof s h)) := by
    intro x hx
    have e : (x:ℝ) ≤ ((x-1:ℕ):ℝ)+1 := by exact_mod_cast (show x ≤ x-1+1 by omega)
    have f := (m.floor (low.trans_lt mt)).bound hx
    simp only [topup, roof, s] at f ⊢
    have ht0 : 0 ≤ h := by linarith [hp.1]
    have hx0 : 0 ≤ (x:ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right e ht0]
  have nn : g.Nonneg (g.roof s h) := by
    intro x _
    have q : 0 ≤ g.roof s h 0 := (m.live.nn 0 (Nat.zero_le _)).trans (dn _ (Nat.zero_le _))
    have v := mul_nonneg (Nat.cast_nonneg (α := ℝ) x) (show 0 ≤ h by linarith [hp.1])
    simp only [roof, Nat.cast_zero] at q ⊢
    linarith
  apply m.minimal hn u (low.trans mu.le) ut
  refine Live.mono (P := g.roof s h) ?_ up
  intro k
  apply w.straight (by omega) hp nn ds
  rw [show g.refill (n-1) = n by unfold refill; omega]
  exact (m.live.mono dn) k

end Admission.Game
