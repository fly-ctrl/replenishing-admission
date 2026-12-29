import Admission.Adjust
import Mathlib.Algebra.Field.Subfield.Basic

/-! Specialise the pivot construction to a subfield of the reals.
    A policy never needs prices outside the field of the two parameters. -/
noncomputable section
namespace Admission.Param
open Filter Topology
variable {K : Subfield ℝ}

def Scalar (K : Subfield ℝ) (f : Curve) : Prop := f 0 ∈ K ∧ ∀ t, f t = f 0

theorem Scalar.sub {f h : Curve} (a : Scalar K f) (b : Scalar K h) :
    Scalar K (fun x => f x - h x) :=
  ⟨K.sub_mem a.1 b.1, fun t => by simp only [a.2 t,b.2 t]⟩
theorem Scalar.add {f h : Curve} (a : Scalar K f) (b : Scalar K h) :
    Scalar K (fun x => f x + h x) :=
  ⟨K.add_mem a.1 b.1, fun t => by simp only [a.2 t,b.2 t]⟩
theorem Scalar.mul {f h : Curve} (a : Scalar K f) (b : Scalar K h) :
    Scalar K (fun x => f x * h x) :=
  ⟨K.mul_mem a.1 b.1, fun t => by simp only [a.2 t,b.2 t]⟩

def fixed (K : Subfield ℝ) : Regular 0 where
  coef := Scalar K
  rhs := Scalar K
  c0 := ⟨K.zero_mem,fun _ => rfl⟩
  c1 := ⟨K.one_mem,fun _ => rfl⟩
  sub := Scalar.sub
  add := Scalar.add
  mul := Scalar.mul
  includeC := fun h => h
  rightSub := Scalar.sub
  rightAdd := Scalar.add
  rightMul := Scalar.mul
  continuous := by
    intro f h
    exact continuous_const.congr (fun t => (h.2 t).symm)
  stable := fun h p => Eventually.of_forall (fun t => by rw [h.2 t]; exact p)

namespace Form
variable {ι : Type} [DecidableEq ι]

theorem evaluate (S : Finset ι) (x : Vars ι) (h : Supported S x)
    (k : ∀ i, x i ∈ K) (p : Form (fixed K) ι) : p.run 0 x ∈ K := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    rw [show x = fun _ => 0 from funext (fun j => h j (by simp))]
    exact p.origin.1
  | @insert i S _ ih =>
    have h' : ∀ j, bump x i (-x i) j ∈ K := by
      intro j
      unfold bump
      apply K.add_mem (k j)
      split
      · exact K.neg_mem (k _)
      · exact K.zero_mem
    have z := ih _ (erase S i h) h'
    rw [p.shift] at z
    have w := K.sub_mem z (K.mul_mem (p.row i).1 (K.neg_mem (k i)))
    simpa using w

theorem descend (S : Finset ι) (s : Finset (Form (fixed K) ι)) (x : Vars ι)
    (support : Supported S x) (h : ∀ f ∈ s, 0 ≤ f.run 0 x) :
    ∃ y : Vars ι, Supported S y ∧ (∀ i, y i ∈ K) ∧ ∀ f ∈ s, 0 ≤ f.run 0 y := by
  classical
  induction S using Finset.induction_on generalizing s x with
  | empty =>
    exact ⟨x,support,fun i => by rw [support i (by simp)]; exact K.zero_mem,h⟩
  | @insert i S _ ih =>
    have z := erase S i support
    by_cases ne : ∃ f ∈ s, f.grad i 0 ≠ 0
    · obtain ⟨p,d,m⟩ := tight s i x h ne
      have reduced : ∀ f ∈ s.image (pivot i p), 0 ≤ f.run 0 (bump x i (-x i)) := by
        intro f hf
        obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
        rw [pivot_shift]
        exact m g hg
      obtain ⟨y,small,ky,ok⟩ := ih _ _ z reduced
      refine ⟨bump y i (-p.run 0 y / p.grad i 0),?_,?_,?_⟩
      · intro j hj
        obtain ⟨ji,js⟩ := by simpa using hj
        simp [bump,ji,small j js]
      · intro j
        unfold bump
        apply K.add_mem (ky j)
        split
        · exact K.div_mem (K.neg_mem (evaluate S y small ky p)) (p.row i).1
        · exact K.zero_mem
      · exact fun f hf => (pivot_iff _ _ _ _ _ d).mp
          (ok _ (Finset.mem_image_of_mem _ hf))
    · push Not at ne
      have red : ∀ f ∈ s, 0 ≤ f.run 0 (bump x i (-x i)) := by
        intro f hf
        simpa only [f.shift,ne f hf,zero_mul,add_zero] using h f hf
      obtain ⟨y,j,k,v⟩ := ih _ _ z red
      exact ⟨y,fun l e => j l (fun mem => e (Finset.mem_insert_of_mem mem)),k,v⟩

theorem exact_order [Fintype ι] (s : Finset (Form (fixed K) ι)) (x : Vars ι) :
    ∃ y : Vars ι, (∀ i, y i ∈ K) ∧ ∀ f ∈ s, ∀ g ∈ s,
      f.run 0 x ≤ g.run 0 x → f.run 0 y ≤ g.run 0 y := by
  classical
  let good := (s ×ˢ s).filter (fun z => z.1.run 0 x ≤ z.2.run 0 x)
  let F := fun z : Form (fixed K) ι × Form (fixed K) ι => sub z.2 z.1
  have m : ∀ f ∈ good.image F, 0 ≤ f.run 0 x := by
    intro f hf
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hf
    exact sub_nonneg.mpr (Finset.mem_filter.mp hp).2
  obtain ⟨y,_,k,v⟩ := descend Finset.univ _ x (fun i h => False.elim (h (Finset.mem_univ i))) m
  refine ⟨y,k,?_⟩
  intro f hf g hg e
  have w : (f,g) ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf,hg⟩,e⟩
  exact sub_nonneg.mp (v _ (Finset.mem_image_of_mem F w))

end Form
end Admission.Param

namespace Admission.Game
open Param
variable {g : Game} {K : Subfield ℝ}

theorem Achievable.field_table (w : g.Achievable) (d : g.D ∈ K) (a : g.a ∈ K) :
    ∃ (σ : Type) (_ : Fintype σ) (M : Machine σ) (P : σ → Row),
      Fintype.card σ ≤ g.sizeBound ∧ g.ProofRows M P ∧
      (∀ s, M.price s ∈ K) ∧ (∀ s x, P s x ∈ K) := by
  classical
  obtain ⟨S,size,c⟩ := w.certified
  obtain ⟨M,z⟩ := c.machine
  let P := fun s : ↥S => s.val.row
  have rd : (fixed K).rhs (fun _ => g.D) := ⟨d,fun _ => rfl⟩
  have ra : (fixed K).coef (fun _ => g.a) := ⟨a,fun _ => rfl⟩
  let F : Atom (↥S) g.B → Form (fixed K) (Atom.Index (↥S) g.B) := Atom.form rd ra
  let s := Finset.univ.image F
  have mem (i : Atom (↥S) g.B) : F i ∈ s := Finset.mem_image_of_mem F (Finset.mem_univ _)
  obtain ⟨y,k,t⟩ := Form.exact_order s (Atom.encode M.price P)
  have e : Atom.Ordered g.B g.D g.a M.price P g.D g.a
      (fun i => y (i,none)) (Atom.decode y) := by
    intro i j
    have v := t _ (mem i) _ (mem j)
    simp only [F,Atom.encoded] at v
    simpa only [Atom.decoded] using v
  refine ⟨↥S,inferInstance,_,_,by rwa [Fintype.card_coe],z.adjust rfl e,
    fun i => k (i,none),?_⟩
  intro i x
  unfold Atom.decode
  split
  · exact k _
  · exact K.zero_mem

end Admission.Game
