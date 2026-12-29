import Admission.Edges

/-! The effect of B consecutive rejections. The operator also works when P
is neither convex nor concave. -/
namespace Admission.Game
variable (g : Game)
def flood (g : Game) (P : Row) (p : ℝ) : ℕ → Row
  | 0 => P
  | k+1 => g.skip (g.flood P p k) p
def sat (P : Row) (p : ℝ) := g.flood P p g.B

variable {g} {P Q : Row} {p q h : ℝ} {n x k : ℕ}
theorem Rise.le (hr : g.Rise P) {i j : ℕ} (e : i ≤ j) (b : j ≤ g.B) : P i ≤ P j := by
  induction e with
  | refl => exact le_rfl
  | @step i _ ih => exact (ih (by omega)).trans (hr i (by omega))

theorem Rise.skip (hr : g.Rise P) : g.Rise (g.skip P p) := by
  intro i bi
  have u := (g.skip_le P p) i bi.le
  have v := hr i bi
  change g.skip P p i ≤ (if i+1 < g.B then min (P (i+1)) (P (i+1+1)-p) else P (i+1))
  split
  · rename_i b
    refine le_min (u.trans v) ?_
    suffices g.skip P p i ≤ P (i+1) - p from
      this.trans (sub_le_sub (hr (i+1) b) le_rfl)
    simp only [Game.skip, if_pos bi, min_le_right]
  · exact u.trans v

theorem Rise.plus (hr : g.Rise P) (z : ℝ) : g.Rise (plus P z) :=
  fun i bi => add_le_add_left (hr i bi) z

theorem Rise.topup (hr : g.Rise P) : g.Rise (topup P) :=
  fun i bi => hr.le (by omega) (by omega)

theorem skip_cap (h0 : P (x+1) ≤ P x + h) (hp : p ≤ h) :
    g.skip P p (x+1) ≤ g.skip P p x + h := by
  by_cases b : x < g.B
  · have a := (g.skip_le P p) (x+1) b
    rw [show g.skip P p x = min (P x) (P (x+1) - p) from if_pos b]
    rcases le_total (P x) (P (x+1)-p) with c | c
    · rw [min_eq_left c]
      linarith
    · rw [min_eq_right c]
      linarith
  · simpa only [Game.skip, if_neg b, if_neg (show ¬ x + 1 < g.B by omega)]

theorem flood_cap (h0 : P (x+1) ≤ P x + h) (hp : p ≤ h) :
    g.flood P p k (x+1) ≤ g.flood P p k x + h := by
  induction k with
  | zero => exact h0
  | succ k ih => exact skip_cap ih hp

theorem Rise.flood (hr : g.Rise P) : g.Rise (g.flood P p k) := by
  induction k with
  | zero => exact hr
  | succ k ih => exact ih.skip

theorem flood_le (g : Game) (P : Row) (p : ℝ) (k : ℕ) : g.Below (g.flood P p k) P := by
  induction k with
  | zero => exact fun _ _ => le_rfl
  | succ k ih => exact (g.skip_le _ _).trans ih

theorem flood_last (g : Game) (P : Row) (p : ℝ) (k : ℕ) :
    g.flood P p k g.B = P g.B := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [flood, skip, if_neg (lt_irrefl _)] using ih

theorem flood_steady (g : Game) (P : Row) (p : ℝ) (k : ℕ) :
    ∀ x, g.B ≤ x+k → g.flood P p (k+1) x = g.flood P p k x := by
  induction k with
  | zero =>
    intro x hx
    simp only [flood, skip, if_neg (show ¬ x < g.B by omega)]
  | succ k ih =>
    intro x hx
    change g.skip (g.flood P p (k+1)) p x = g.flood P p (k+1) x
    rw [skip]
    split
    · rw [ih (x+1) (by omega)]
      rw [show g.flood P p (k+1) x = min (g.flood P p k x)
        (g.flood P p k (x+1)-p) from if_pos (by omega)]
      exact min_eq_left (min_le_right _ _)
    · rfl

theorem sat_slope (g : Game) (P : Row) (p : ℝ) : g.Slope (g.sat P p) p := by
  intro x hx
  have h := g.flood_steady P p g.B x (by omega)
  change g.skip (g.sat P p) p x = g.sat P p x at h
  rw [skip, if_pos hx] at h
  exact (le_sub_iff_add_le).mp ((le_min_iff.mp h.ge).2)

theorem Below.flood (b : g.Below P Q) (e : q ≤ p) (k : ℕ) :
    g.Below (g.flood P p k) (g.flood Q q k) := by
  induction k with
  | zero => exact b
  | succ k ih =>
    intro x hx
    simp only [Game.flood, Game.skip]
    split
    · exact min_le_min (ih _ hx) (sub_le_sub (ih (x+1) (by omega)) e)
    · exact ih _ hx

theorem sat_anti (g : Game) (P : Row) (e : q ≤ p) :
    g.Below (g.sat P p) (g.sat P q) :=
  Below.flood (g := g) (P := P) (Q := P) (fun _ _ => le_rfl) e _

theorem flood_close (g : Game) (P : Row) (e : q ≤ p) (k : ℕ) :
    g.Below (g.flood P q k) (plus (g.flood P p k) (k * (p-q))) := by
  induction k with
  | zero => intro x _; simp [flood, plus]
  | succ k ih =>
    intro x hx
    have v := ih x hx
    simp only [plus] at v
    simp only [flood, skip, plus, Nat.cast_add, Nat.cast_one]
    split
    · have w := ih (x+1) (by omega)
      simp only [plus] at w
      have a := min_le_left (g.flood P q k x) (g.flood P q k (x+1)-q)
      have b := min_le_right (g.flood P q k x) (g.flood P q k (x+1)-q)
      rcases le_total (g.flood P p k x) (g.flood P p k (x+1)-p) with c | c
      · rw [min_eq_left c]
        linarith
      · rw [min_eq_right c]
        linarith
    · linarith

theorem Live.flood (w : g.Live n P) (hp : g.Price p)
    (force : 0 < n → ¬ g.Live (n-1) (g.pay P p)) (k : ℕ) :
    g.Live n (g.flood P p k) := by
  induction k with
  | zero => exact w
  | succ k ih =>
    rcases ih.move hp with s | ⟨hn,o⟩
    · exact s
    · exact False.elim (force hn (o.mono (((g.flood_le P p k).skip p).plus le_rfl)))

theorem Live.sat_of_no_room (w : g.Live n P) (hp : g.Price p)
    (no : ¬ g.Live (n-1) (plus P (g.a*p))) : g.Live n (g.sat P p) :=
  w.flood hp (fun _ b => no (b.mono ((g.skip_le P p).plus le_rfl))) _

end Admission.Game
