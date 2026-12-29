import Admission.Eliminate
import Admission.Adjust

/-! Transfer an entire closed table when two parameter pairs agree on
    a finite list of polynomial signs fixed by capacity alone. -/
noncomputable section
namespace Admission.Param.Atom
open Polynomial
variable {σ τ : Type} {B : ℕ}

def relabel (e : σ → τ) : Atom σ B → Atom τ B
  | nil => nil
  | unit => unit
  | span => span
  | price s => price (e s)
  | column s x => column (e s) x
  | plusPrice s x j => plusPrice (e s) x (e j)
  | plusSpan s x => plusSpan (e s) x
  | paid s x => paid (e s) x

theorem relabeled (e : σ → τ) (a D : ℝ) (T : τ → ℝ) (P : τ → Row) (z : Atom σ B) :
    value D a T P (relabel e z) = value D a (T ∘ e) (P ∘ e) z := by
  cases z <;> rfl

variable [DecidableEq σ]
open LinearTest (variableAt constant times)

def express : Atom σ B → LinearTest (Index σ B)
  | nil => constant ⟨0,0⟩
  | unit => constant ⟨0,1⟩
  | span => constant ⟨1,0⟩
  | price s => variableAt (s,none)
  | column s x => variableAt (s,some x)
  | plusPrice s x j => (variableAt (s,some x)).add (variableAt (j,none))
  | plusSpan s x => (variableAt (s,some x)).add (constant ⟨1,0⟩)
  | paid s x => (variableAt (s,some x)).add (times X (variableAt (s,none)))

theorem given (a D : ℝ) (T : σ → ℝ) (P : σ → Row) (z : Atom σ B) :
    (express z).val a D (encode T P) = value D a T P z := by
  cases z <;> simp [express,LinearTest.val_add,constant,Test.run,variableAt,
    value,encode,times]

theorem recovered (a D : ℝ) (y : Vars (Index σ B)) (z : Atom σ B) :
    (express z).val a D y = value D a (fun i => y (i,none)) (decode y) z := by
  cases z <;> simp [express,LinearTest.val_add,constant,Test.run,variableAt,
    value,decode_at,times]

omit [DecidableEq σ] in
theorem region (σ : Type) [Fintype σ] (B : ℕ) :
    ∃ cuts : Finset Test, ∀ a D b E, Test.Same cuts a D b E →
      ∀ (T : σ → ℝ) (P : σ → Row), ∃ U Q, Ordered B D a T P E b U Q := by
  classical
  let code := fun z : Atom σ B × Atom σ B => (express z.2).sub (express z.1)
  obtain ⟨cuts,f⟩ := LinearTest.project Finset.univ (Finset.univ.image code)
  refine ⟨cuts,?_⟩
  intro a D b E h T P
  obtain ⟨y,_,v⟩ := f a D b E h (encode T P) (fun i hi => (hi (Finset.mem_univ _)).elim)
  refine ⟨fun i => y (i,none),decode y,?_⟩
  intro i j m
  have t := v (code (i,j)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  simp only [code,LinearTest.sub,given,sub_nonneg] at t
  simp only [recovered] at t
  exact t m

omit [DecidableEq σ] in
theorem uniform (B N : ℕ) :
    ∃ cuts : Finset Test, ∀ a D b E, Test.Same cuts a D b E →
      ∀ (σ : Type) [Fintype σ], Fintype.card σ ≤ N →
      ∀ (T : σ → ℝ) (P : σ → Row), ∃ U Q, Ordered B D a T P E b U Q := by
  classical
  obtain ⟨cuts,t⟩ := region (Fin N) B
  refine ⟨cuts,?_⟩
  intro a D b E h σ _ card T P
  let e := fun s => Fin.castLE card (Fintype.equivFin σ s)
  have inj : Function.Injective e := fun x y he =>
    (Fintype.equivFin σ).injective (Fin.ext (congrArg (@Fin.val N) he))
  let A := Function.extend e T (fun _ => 0)
  let W := Function.extend e P (fun _ => fun _ => 0)
  have ha : A ∘ e = T := funext fun x => inj.extend_apply T (fun _ => 0) x
  have hw : W ∘ e = P := funext fun x => inj.extend_apply P (fun _ => fun _ => 0) x
  obtain ⟨U,Q,k⟩ := t a D b E h A W
  refine ⟨U ∘ e,Q ∘ e,?_⟩
  intro i j
  have z := k (relabel e i) (relabel e j)
  simpa only [relabeled,ha,hw] using z

end Admission.Param.Atom

namespace Admission.Game
open Param
theorem finite_tests (B : ℕ) :
    ∃ cuts : Finset Test, ∀ g h : Game, g.B = B → h.B = B →
      Test.Same cuts g.a g.D h.a h.D → g.Achievable → h.Achievable := by
  classical
  obtain ⟨cuts,t⟩ := Atom.uniform B ((B+1)*2^(4*B*B+B+1))
  refine ⟨cuts,?_⟩
  intro g h bg bh same w
  obtain ⟨S,sz,c⟩ := w.certified
  obtain ⟨M,z⟩ := c.machine
  subst B
  have size : Fintype.card (↥S) ≤ (g.B+1)*2^(4*g.B*g.B+g.B+1) := by
    rw [Fintype.card_coe]
    exact sz
  obtain ⟨U,Q,y⟩ := t _ _ _ _ same _ size M.price (fun s => s.val.row)
  exact ⟨_,(z.adjust bh y).correct⟩

end Admission.Game
