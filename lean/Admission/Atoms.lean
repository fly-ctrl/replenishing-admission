import Admission.Sensitivity
import Mathlib.Tactic.DeriveFintype

/-! All linear forms needed in a proof table. The topology and stock
    labels are fixed, prices and rows are variables. -/
noncomputable section
namespace Admission.Param
open Filter Topology

inductive Atom (σ : Type) (B : ℕ) where
  | nil
  | unit
  | span
  | price (s : σ)
  | column (s : σ) (x : Fin (B+1))
  | plusPrice (s : σ) (x : Fin (B+1)) (j : σ)
  | plusSpan (s : σ) (x : Fin (B+1))
  | paid (s : σ) (x : Fin (B+1))
  deriving Fintype

namespace Atom
variable {σ : Type} {B : ℕ} {u : ℝ} {r : Regular u} {a D : Curve}

def value (d c : ℝ) (T : σ → ℝ) (P : σ → Row) : Atom σ B → ℝ
  | nil => 0
  | unit => 1
  | span => d
  | price s => T s
  | column s x => P s x.val
  | plusPrice s x j => P s x.val + T j
  | plusSpan s x => P s x.val + d
  | paid s x => P s x.val + c*T s

def Ordered (B : ℕ) (d c : ℝ) (T : σ → ℝ) (P : σ → Row)
    (e b : ℝ) (U : σ → ℝ) (Q : σ → Row) : Prop :=
  ∀ i j : Atom σ B, value d c T P i ≤ value d c T P j →
    value e b U Q i ≤ value e b U Q j

abbrev Index (σ : Type) (B : ℕ) := σ × Option (Fin (B+1))

def encode (T : σ → ℝ) (P : σ → Row) : Vars (Index σ B)
  | (s,none) => T s
  | (s,some x) => P s x.val

def decode (y : Vars (Index σ B)) (s : σ) : Row := fun x =>
  if h : x < B+1 then y (s,some ⟨x,h⟩) else 0

theorem decode_at (y : Vars (Index σ B)) (s : σ) (x : Fin (B+1)) :
    decode y s x.val = y (s,some x) := by simp [decode,x.isLt]

variable [DecidableEq σ]
def form (rd : r.rhs D) (ra : r.coef a) : Atom σ B → Form r (Index σ B)
  | nil => Form.constant _ (r.includeC r.c0)
  | unit => Form.constant _ (r.includeC r.c1)
  | span => Form.constant _ rd
  | price s => Form.coord r (s,none)
  | column s x => Form.coord r (s,some x)
  | plusPrice s x j => (Form.coord r (s,some x)).add (Form.coord r (j,none))
  | plusSpan s x => (Form.coord r (s,some x)).add (Form.constant _ rd)
  | paid s x => (Form.coord r (s,some x)).add (Form.times _ ra (Form.coord r (s,none)))

theorem encoded (rd : r.rhs D) (ra : r.coef a) (T : σ → ℝ) (P : σ → Row)
    (i : Atom σ B) : (form rd ra i).run u (encode T P) = value (D u) (a u) T P i := by
  cases i <;> rfl

theorem decoded (rd : r.rhs D) (ra : r.coef a) (t : ℝ)
    (y : Vars (Index σ B)) (i : Atom σ B) :
    (form rd ra i).run t y = value (D t) (a t) (fun s => y (s,none)) (decode y) i := by
  cases i <;> simp only [form,value,decode_at] <;> rfl

theorem nearby [Fintype σ] (B : ℕ) (rd : r.rhs D) (ra : r.coef a)
    (T : σ → ℝ) (P : σ → Row) :
    ∀ᶠ t in 𝓝 u, ∃ U Q, Ordered B (D u) (a u) T P (D t) (a t) U Q := by
  classical
  let F : Atom σ B → Form r (Index σ B) := form rd ra
  let s := Finset.univ.image F
  have mem (i : Atom σ B) : F i ∈ s := Finset.mem_image_of_mem F (Finset.mem_univ _)
  filter_upwards [Form.comparisons s (encode T P)] with t h
  obtain ⟨y,c⟩ := h
  refine ⟨fun s => y (s,none),decode y,?_⟩
  intro i j
  have w := c _ (mem i) _ (mem j)
  simp only [F,encoded] at w
  simpa only [decoded] using w

end Atom
end Admission.Param
