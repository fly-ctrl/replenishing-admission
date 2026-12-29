import Admission.Rank

/-! The first i adjacent differences have already been bounded by the
next cap. Each refill adds one such difference. Purchases cost one step. -/
namespace Admission.Game
variable (g : Game)
structure Layers (P : Row) (h : ℝ) (i : ℕ) : Prop where
  all : g.Upper P h
  early : ∀ x < i, P (x+1) ≤ P x+g.next h

noncomputable def fuel (h : ℝ) (l i n : ℕ) := 2 * (g.B * (l + (g.cut h).card) - i) + n
def depth := 4*g.B*g.B + g.B

def Funded (n : ℕ) (P : Row) (d : ℕ) : Prop :=
  ∃ h l i, g.Price h ∧ h ≤ g.scale^l ∧ i < g.B ∧
    g.Layers P h i ∧ g.fuel h l i n ≤ d

variable {g} {P Q : Row} {h t : ℝ} {n d i l : ℕ}

theorem Root.funded (w : g.Root) (b : n ≤ g.B) (u : g.Upper P g.D) :
    g.Funded n P g.depth := by
  refine ⟨g.D,g.B+1,0,⟨g.upper,le_rfl⟩,w.scale_bound,g.cap,⟨u,by intros; omega⟩,?_⟩
  have le : g.B+1+(g.cut g.D).card ≤ 2*g.B := by
    have := g.cut_size g.D
    have := g.cap
    omega
  have e := Nat.mul_le_mul_left g.B le
  unfold fuel depth
  rw [Nat.sub_zero]
  calc
    _ ≤ 2*(g.B*(2*g.B)) + g.B := by omega
    _ = _ := by ring

theorem Layers.update (a : g.Layers P h i) (m : g.Normal n P t Q)
    (p : g.Price h) (b : t ≤ g.next h) : g.Layers Q h i :=
  ⟨fun x hx => m.cap x h (a.all _ hx) (b.trans (g.next_le p)),
   fun x hx => m.cap x _ (a.early _ hx) b⟩

theorem Layers.pay (a : g.Layers Q h i) (p : g.Price h) (b : t ≤ g.next h) :
    g.Layers (g.pay Q t) h i := by
  constructor
  · intro x hx
    have e := skip_cap (g := g) (a.all _ hx) (b.trans (g.next_le p))
    simp only [Game.pay, plus]
    linarith
  · intro x hx
    have e := skip_cap (g := g) (a.early _ hx) b
    simp only [Game.pay, plus]
    linarith

theorem Layers.fill (a : g.Layers Q h i) (p : g.Price h) :
    g.Layers (topup Q) h (i+1) := by
  constructor
  · intro x hx
    cases x with
    | zero => simp only [topup, Nat.zero_add, Nat.sub_self]
              linarith [p.1]
    | succ x => exact a.all x (by omega)
  · intro x hx
    cases x with
    | zero =>
      change Q 0 ≤ Q 0 + g.next h
      linarith [g.next_one h]
    | succ x => exact a.early x (by omega)

theorem Layers.next_funded (a : g.Layers Q h (i+1)) (hp : g.Price h) (hh : 1 < h)
    (s : h ≤ g.scale^l) (ib : i < g.B) (e : g.fuel h l i n ≤ d) :
    g.Funded (g.refill n) Q (d-1) := by
  have lpos : 0 < l := by
    by_contra! hl
    rw [show l=0 by omega,pow_zero] at s
    exact hh.not_ge s
  have b := Nat.mul_le_mul_left g.B (show 1 ≤ l+(g.cut h).card by omega)
  rw [Nat.mul_one] at b
  have v : g.fuel h l (i+1) (g.refill n) ≤ d-1 := by
    unfold fuel refill at *
    omega
  rcases lt_or_eq_of_le (show i+1 ≤ g.B from ib) with lt | eq
  · exact ⟨h,l,i+1,hp,s,lt,a,v⟩
  obtain ⟨j,p,dec⟩ := g.next_progress hp hh s
  refine ⟨g.next h,j,0,g.next_price hp,p,g.cap,⟨?_,by intros; omega⟩,?_⟩
  · exact fun x hx => a.early x (by omega)
  have delta := Nat.mul_le_mul_left g.B dec
  rw [Nat.mul_succ] at delta
  unfold fuel at *
  omega

theorem Funded.advance (a : g.Funded n P d) (w : g.Root) (b : n ≤ g.B)
    (v : g.Live n P) (r : g.Rise P) (c : ¬ g.Below (g.anchor n) P)
    (m : g.Normal n P t Q) :
    0 < d ∧ g.Funded (g.refill n) (topup Q) (d-1) ∧
      g.Funded (n-1) (g.pay Q t) (d-1) := by
  obtain ⟨h,l,j,p,s,jb,u,f⟩ := a
  have lt : g.mark n < h := by
    by_contra! e
    exact c (v.dominates r (fun x hx => (u.all x hx).trans (add_le_add_right e _)))
  have hn : 0 < n := by
    by_contra! e
    rw [mark,if_pos (by omega : n = 0)] at lt
    exact lt.not_ge p.2
  have bn : n < g.B := by
    by_contra! e
    have eq := le_antisymm b e
    subst n
    exact c (w.anchor_full.trans v.nn)
  have hi : 1 < h := (w.mark_price b).1.trans_lt lt
  have lte := m.next_bound w hn bn u.all p lt
  have q := u.update m p lte
  refine ⟨by unfold fuel at f; omega,
          (q.fill p).next_funded p hi s jb f,
          h,l,j,p,s,jb,q.pay p lte,?_⟩
  unfold fuel at *
  omega

end Admission.Game
