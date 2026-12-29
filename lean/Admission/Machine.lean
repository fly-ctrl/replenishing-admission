import Admission.Table

/-! A deterministic real-threshold machine. No free external balance, clock,
or offline signal is available to the transition function. -/
noncomputable section
namespace Admission

structure Machine (σ : Type) where
  start : σ
  stock : σ → ℕ
  price : σ → ℝ
  up : σ → σ
  down : σ → σ

namespace Machine
variable {σ : Type} (M : Machine σ)
def take (s : σ) (p : ℝ) : Bool := decide (0 < M.stock s ∧ M.price s ≤ p)
def go (s : σ) : Event → σ
  | .fill => M.up s
  | .bid p => if M.take s p then M.down s else s

def locate (M : Machine σ) (s : σ) : List Event → σ
  | [] => s
  | e :: h => M.go (M.locate s h) e

def policy (s : σ) : Policy := fun h p => M.take (M.locate s h) p

theorem locate_extend (s : σ) (h : List Event) (e : Event) :
    M.locate s (h ++ [e]) = M.locate (M.go s e) h := by
  induction h with
  | nil => rfl
  | cons u h ih => simp only [List.cons_append, locate, ih]

theorem residual (s : σ) (e : Event) : after (M.policy s) e = M.policy (M.go s e) := by
  funext h p
  simp only [after, policy, locate_extend]

theorem now (s : σ) (p : ℝ) : M.policy s [] p = true ↔
    0 < M.stock s ∧ M.price s ≤ p := by
  exact decide_eq_true_eq.to_iff

end Machine

namespace Game
structure Physical {σ : Type} (g : Game) (M : Machine σ) : Prop where
  start : M.stock M.start = g.B
  cap : ∀ s, M.stock s ≤ g.B
  legal : ∀ s, g.Price (M.price s)
  fill : ∀ s, M.stock (M.up s) = g.refill (M.stock s)
  buy : ∀ s, 0 < M.stock s → M.stock (M.down s) = M.stock s - 1

structure ProofRows {σ : Type} (g : Game) (M : Machine σ) (P : σ → Row) : Prop where
  physical : g.Physical M
  zero : g.Below (P M.start) (flat 0)
  nn : ∀ s, g.Nonneg (P s)
  rise : ∀ s, g.Rise (P s)
  refuse : ∀ s, 1 < M.price s → g.Slope (P s) (M.price s)
  empty : ∀ s, M.stock s = 0 → g.Slope (P s) g.D
  fill : ∀ s, g.Below (P (M.up s)) (topup (P s))
  buy : ∀ s, 0 < M.stock s → g.Below (P (M.down s)) (g.pay (P s) (M.price s))

def Implemented (g : Game) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (M : Machine σ),
    Fintype.card σ ≤ g.sizeBound ∧ g.Physical M ∧ g.Competitive (M.policy M.start)

variable {σ : Type} {g : Game} {M : Machine σ} {P : σ → Row}

theorem ProofRows.bid (c : g.ProofRows M P) (s : σ) {p : ℝ} (hp : g.Price p) :
    let u := M.go s (.bid p)
    let b := M.take s p
    M.stock u = (if b then M.stock s - 1 else M.stock s) ∧
    g.Below (P u) (plus (g.skip (P s) p) (if b then g.a*p else 0)) := by
  simp only [Machine.go, Machine.take, decide_eq_true_eq]
  split
  · rename_i e
    exact ⟨c.physical.buy s e.1, (c.buy s e.1).trans (g.pay_increasing _ e.2)⟩
  · rename_i e
    have eq : g.skip (P s) p = P s := by
      by_cases hn : 0 < M.stock s
      · have lo : p < M.price s := lt_of_not_ge (fun l => e ⟨hn,l⟩)
        exact (c.refuse s (hp.1.trans_lt lo)).skip_eq lo.le
      · exact (c.empty s (by omega)).skip_eq hp.2
    rw [eq]
    exact ⟨rfl,fun _ _ => le_add_of_nonneg_right le_rfl⟩

theorem ProofRows.bound (c : g.ProofRows M P) (s : σ) :
    g.Bounds (M.stock s) (P s) (M.policy s) := by
  intro x hx w hw
  induction w generalizing s x with
  | nil => simpa only [offline,online,mul_zero,add_zero] using c.nn s x hx
  | cons e w ih =>
    cases e with
    | fill =>
      rw [offline,online,M.residual,Machine.go, ← c.physical.fill s]
      have v := c.fill s (g.refill x) (min_le_left _ _)
      have le : g.refill x-1 ≤ x := by unfold refill; omega
      have u := v.trans ((c.rise s).le le hx)
      exact (ih (M.up s) (g.refill x) (min_le_left _ _) hw).trans
        (add_le_add_left u _)
    | bid p z =>
      change g.Price p ∧ _ at hw
      have e := c.bid s hw.1
      let u := M.go s (.bid p)
      let b := M.take s p
      have q : g.online (M.stock s) (M.policy s) (.bid p z :: w) =
          (if b then p else 0) + g.online (M.stock u) (M.policy u) w := by
        rw [online,M.residual]
        change (if b = true ∧ 0 < M.stock s then _ else _) = _
        rw [show M.stock u = (if b then M.stock s - 1 else M.stock s) from e.1]
        by_cases k : b = true
        · have hn := ((M.now s p).mp k).1
          rw [if_pos ⟨k, hn⟩, if_pos k, if_pos k]
        · rw [if_neg (fun t => k t.1), if_neg k, if_neg k, zero_add]
      have cost : g.a * (if b then p else 0) = (if b then g.a*p else 0) := by
        split <;> simp
      rw [q, mul_add, cost, offline]
      split
      · rename_i h
        have b1 : x-1 < g.B := by omega
        have v := e.2 (x-1) (by omega)
        simp only [plus,skip,if_pos b1,show x-1+1=x by omega] at v
        have z1 := min_le_right (P s (x-1)) (P s x-p)
        have z2 := ih u (x-1) (by omega) hw.2
        dsimp [b,u] at *
        linarith
      · have v := e.2 x hx
        have z1 := g.skip_le (P s) p x hx
        have z2 := ih u x hx hw.2
        unfold plus at v
        dsimp [b,u] at *
        linarith

theorem ProofRows.correct (c : g.ProofRows M P) : g.Competitive (M.policy M.start) := by
  intro w hw
  have e := c.bound M.start g.B le_rfl w hw
  rw [c.physical.start] at e
  exact e.trans (add_le_of_nonpos_left (c.zero _ le_rfl))

end Game
end Admission
