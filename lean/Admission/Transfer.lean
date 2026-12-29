import Admission.Equivalence

/-! Transferring between price spans, with a controlled finite-horizon error. -/
namespace Admission.Game
variable {g h : Game} {m δ : ℝ} {n k : ℕ} {P : Row}

def lifted (m c : ℝ) (P : Row) : Row := fun x => m * P x + c

theorem Ok.transfer (w : g.Ok k n P) (b : h.B = g.B) (scale : 1 ≤ m)
    (d : h.D ≤ m*g.D) (err : 0 ≤ δ) (fac : m*g.a ≤ h.a + δ) :
    h.Ok k n (lifted m ((k:ℝ)*δ*h.D) P) := by
  have mp : 0 ≤ m := by linarith
  induction k generalizing n P with
  | zero =>
    intro x hx
    simp only [lifted,Nat.cast_zero,zero_mul,add_zero]
    exact mul_nonneg mp (w.nn x (hx.trans b.le))
  | succ k ih =>
    let c : ℝ := (k:ℝ)*δ*h.D
    let c' : ℝ := ((k+1:ℕ):ℝ)*δ*h.D
    have diff : c' = c + δ*h.D := by unfold c' c; push_cast; ring
    have gap := mul_nonneg err h.dpos.le
    have inc : c ≤ c' := by linarith
    obtain ⟨nn,fill,bid⟩ := w
    refine ⟨?_,?_,?_⟩
    · intro x hx
      exact add_nonneg (mul_nonneg mp (nn x (hx.trans b.le)))
        (mul_nonneg (mul_nonneg (by positivity) err) h.dpos.le)
    · rw [show h.refill n = g.refill n by simp [refill,b]]
      exact (ih fill).mono (fun _ _ => add_le_add le_rfl inc)
    intro p hp
    let q := min p g.D
    have qp : q ≤ p := min_le_left _ _
    have price : g.Price q := ⟨le_min hp.1 g.upper,min_le_right _ _⟩
    have pq : p ≤ m*q := by
      rw [show m*q = min (m*p) (m*g.D) from mul_min_of_nonneg _ _ mp]
      exact le_min (le_mul_of_one_le_left (by linarith [hp.1]) scale) (hp.2.trans d)
    have edge (x : ℕ) :
        m * g.skip P q x ≤ h.skip (fun y => m*P y) p x := by
      simp only [skip,b]
      split
      · apply le_min (mul_le_mul_of_nonneg_left (min_le_left _ _) mp)
        have z := mul_le_mul_of_nonneg_left (min_le_right (P x) (P (x+1)-q)) mp
        linarith
      · exact le_rfl
    have eq : h.skip (lifted m c' P) p = plus (h.skip (fun y => m*P y) p) c' :=
      h.skip_plus _ _ _
    rcases bid q price with no | ⟨hn,yes⟩
    · left
      change h.Ok k n (h.skip (lifted m c' P) p)
      rw [eq]
      exact (ih no).mono (fun x _ => add_le_add (edge x) inc)
    · refine .inr ⟨hn,(ih yes).mono ?_⟩
      have unit : m*g.a*q ≤ h.a*p + δ*h.D := by
        have e := mul_le_mul_of_nonneg_right fac (show 0 ≤ q by linarith [price.1])
        linarith [mul_le_mul_of_nonneg_left qp h.apos.le,
          mul_le_mul_of_nonneg_left (qp.trans hp.2) err]
      intro x _
      change m * (g.skip P q x + g.a*q) + c ≤ h.skip (lifted m c' P) p x + h.a*p
      rw [eq]
      unfold plus
      linarith [edge x]

theorem Root.stretch (w : g.Root) (b : h.B = g.B)
    (a : g.a ≤ h.a) (d : h.D*g.a ≤ g.D*h.a) : h.Root := by
  let m := h.a/g.a
  have scale : 1 ≤ m := (one_le_div g.apos).mpr a
  have span : h.D ≤ m*g.D := by
    rw [show m*g.D = g.D*h.a/g.a by unfold m; ring]
    exact (le_div_iff₀ g.apos).mpr d
  have fac : m*g.a ≤ h.a + 0 := by simp [m,g.apos.ne']
  intro k
  rw [b]
  exact ((w k).transfer b scale span le_rfl fac).mono
    (fun _ _ => by simp [lifted,flat])

theorem Achievable.stretch (w : g.Achievable) (b : h.B = g.B)
    (a : g.a ≤ h.a) (d : h.D*g.a ≤ g.D*h.a) : h.Achievable :=
  (horizon_iff h).mpr (w.root.stretch b a d)

/-- Approximating from above suffices. The same target game works at every depth. -/
theorem closed_factor (g : Game) (w : ∀ δ : ℝ, 0 < δ →
    ∃ h : Game, h.B = g.B ∧ h.D = g.D ∧ h.a ≤ g.a + δ ∧ h.Achievable) :
    g.Achievable := by
  apply (horizon_iff g).mpr
  intro k
  apply Ok.closed
  intro e he
  let t := (k:ℝ)*g.D
  have n : 0 ≤ t := mul_nonneg (by positivity) g.dpos.le
  let δ := e/(t+1)
  have pos : 0 < δ := div_pos he (by linarith)
  have small : (k:ℝ)*δ*g.D ≤ e := by
    have f : δ*(t+1) ≤ e := (le_div_iff₀ (by linarith : 0 < t+1)).mp le_rfl
    unfold t at f
    linarith
  obtain ⟨h,b,d,a,win⟩ := w δ pos
  have m := (win.root k).transfer b.symm (m := 1) le_rfl
    (by rw [one_mul,d]) pos.le (by rw [one_mul]; exact a)
  rw [b] at m
  exact m.mono (fun _ _ => by simpa [lifted,plus,flat] using small)

end Admission.Game
