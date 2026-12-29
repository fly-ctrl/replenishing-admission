import Admission.Model

/-! Finite-horizon viability, with a single action serving all offline balances. -/
namespace Admission.Game
variable (g : Game)
def Below (P Q : Row) : Prop := ∀ x ≤ g.B, P x ≤ Q x
def Nonneg (P : Row) : Prop := ∀ x ≤ g.B, 0 ≤ P x
def Rise (P : Row) : Prop := ∀ x < g.B, P x ≤ P (x+1)
def Slope (P : Row) (s : ℝ) : Prop := ∀ x < g.B, P x + s ≤ P (x+1)

def topup (P : Row) : Row := fun x => P (x-1)
def skip (P : Row) (p : ℝ) : Row := fun x =>
  if x < g.B then min (P x) (P (x+1) - p) else P x
def pay (P : Row) (p : ℝ) : Row := plus (g.skip P p) (g.a * p)

def Ok (g : Game) : ℕ → ℕ → Row → Prop
  | 0, _, P => g.Nonneg P
  | k+1, n, P => g.Nonneg P ∧ g.Ok k (g.refill n) (topup P) ∧
     ∀ p, g.Price p → g.Ok k n (g.skip P p) ∨ (0 < n ∧ g.Ok k (n-1) (g.pay P p))

def Live (n : ℕ) (P : Row) : Prop := ∀ k, g.Ok k n P
def Root : Prop := g.Live g.B (flat 0)

variable {g} {P Q : Row} {n k : ℕ} {p t : ℝ}
theorem Below.trans {T : Row} (h : g.Below P Q) (u : g.Below Q T) : g.Below P T :=
  fun x hx => (h x hx).trans (u x hx)
theorem Below.plus (h : g.Below P Q) {c d : ℝ} (cd : c ≤ d) :
    g.Below (Admission.plus P c) (Admission.plus Q d) :=
  fun x hx => add_le_add (h x hx) cd
theorem Below.topup (h : g.Below P Q) : g.Below (topup P) (topup Q) :=
  fun x hx => h (x-1) (by omega)
theorem Below.skip (h : g.Below P Q) (p : ℝ) : g.Below (g.skip P p) (g.skip Q p) := by
  intro x hx
  simp only [Game.skip]
  split
  · exact min_le_min (h x hx) (sub_le_sub (h (x+1) (by omega)) le_rfl)
  · exact h x hx

theorem skip_le (g : Game) (P : Row) (p : ℝ) : g.Below (g.skip P p) P := by
  intro x hx
  unfold skip
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem Ok.mono (h : g.Ok k n P) (b : g.Below P Q) : g.Ok k n Q := by
  induction k generalizing n P Q with
  | zero => exact fun x hx => le_trans (h x hx) (b x hx)
  | succ k ih =>
    rw [Ok] at h ⊢
    refine ⟨fun x hx => le_trans (h.1 x hx) (b x hx), ih h.2.1 b.topup, ?_⟩
    intro p hp
    rcases h.2.2 p hp with s | ⟨hn,o⟩
    · exact .inl (ih s (b.skip p))
    · exact .inr ⟨hn, ih o ((b.skip p).plus le_rfl)⟩

theorem Ok.nn (h : g.Ok k n P) : g.Nonneg P := by
  cases k with
  | zero => exact h
  | succ k => exact (show g.Nonneg P ∧ _ from h).1

theorem Ok.shorten (h : g.Ok (k+1) n P) : g.Ok k n P := by
  induction k generalizing n P with
  | zero => exact h.nn
  | succ k ih =>
    rw [Ok] at h ⊢
    refine ⟨h.1, ih h.2.1, ?_⟩
    intro p hp
    exact (h.2.2 p hp).imp (fun s => ih s) (fun s => ⟨s.1, ih s.2⟩)

theorem Ok.cut {l : ℕ} (h : g.Ok k n P) (hl : l ≤ k) : g.Ok l n P := by
  induction hl with
  | refl => exact h
  | step _ ih => exact ih h.shorten

theorem Live.mono (h : g.Live n P) (b : g.Below P Q) : g.Live n Q :=
  fun k => (h k).mono b

theorem Live.nn (h : g.Live n P) : g.Nonneg P := h 0

theorem Live.fill (h : g.Live n P) : g.Live (g.refill n) (topup P) := by
  intro k
  have e := h (k+1)
  rw [Ok] at e
  exact e.2.1

theorem Live.move (h : g.Live n P) (hp : g.Price p) :
    g.Live n (g.skip P p) ∨ (0 < n ∧ g.Live (n-1) (g.pay P p)) := by
  by_cases s : g.Live n (g.skip P p)
  · exact .inl s
  unfold Live at s
  push Not at s
  obtain ⟨k,hk⟩ := s
  have r (l : ℕ) : 0 < n ∧ g.Ok l (n-1) (g.pay P p) := by
    have e := h (max k l+1)
    rw [Ok] at e
    obtain ih | ih := e.2.2 p hp
    · exact False.elim (hk (ih.cut (le_max_left _ _)))
    · exact ⟨ih.1, ih.2.cut (le_max_right _ _)⟩
  exact .inr ⟨(r 0).1, fun l => (r l).2⟩

theorem topup_plus (P : Row) (c : ℝ) : topup (plus P c) = plus (topup P) c := rfl

theorem skip_plus (g : Game) (P : Row) (p c : ℝ) :
    g.skip (plus P c) p = plus (g.skip P p) c := by
  funext x
  simp only [skip, plus]
  split
  · rw [show P (x+1) + c - p = P (x+1) - p + c by ring, min_add_add_right]
  · rfl
theorem pay_plus (g : Game) (P : Row) (p c : ℝ) :
    g.pay (plus P c) p = plus (g.pay P p) c := by
  unfold pay
  rw [skip_plus]
  funext x
  simp only [plus]
  ring

theorem Ok.approx_nn (h : ∀ ε : ℝ, 0 < ε → g.Ok k n (plus P ε)) : g.Nonneg P := by
    intro x hx
    by_contra! e
    have r := (h (-P x/2) (by linarith)).nn x hx
    unfold plus at r
    linarith

theorem Ok.closed (h : ∀ ε : ℝ, 0 < ε → g.Ok k n (plus P ε)) : g.Ok k n P := by
  induction k generalizing n P with
  | zero => exact Ok.approx_nn h
  | succ k ih =>
    have e (ε : ℝ) (he : 0 < ε) := h ε he
    simp only [Ok, topup_plus, skip_plus, pay_plus] at e
    rw [Ok]
    refine ⟨Ok.approx_nn h, ih (fun ε he => (e ε he).2.1), ?_⟩
    intro p hp
    by_cases s : ∀ ε : ℝ, 0 < ε → g.Ok k n (plus (g.skip P p) ε)
    · exact .inl (ih s)
    push Not at s
    obtain ⟨δ,hd,hs⟩ := s
    have r (ε : ℝ) (he : 0 < ε) : 0 < n ∧ g.Ok k (n-1) (plus (g.pay P p) ε) := by
      obtain b | ⟨hn,b⟩ := (e _ (lt_min hd he)).2.2 p hp
      · exact False.elim (hs (b.mono fun x _ => add_le_add_right (min_le_left _ _) _))
      · exact ⟨hn,b.mono (fun x _ => add_le_add_right (min_le_right _ _) _)⟩
    exact .inr ⟨(r 1 one_pos).1, ih (fun ε he => (r ε he).2)⟩

theorem Live.closed (h : ∀ ε : ℝ, 0 < ε → g.Live n (plus P ε)) : g.Live n P :=
  fun k => Ok.closed (fun ε he => h ε he k)

end Admission.Game
