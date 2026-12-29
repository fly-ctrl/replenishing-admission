import Admission.Model
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Max

/-! A parametric linear feasibility lemma. Eliminate one free coordinate by
    pivoting at the nearest tight inequality. Denominators are cleared with
    *squares*, so that a change of sign cannot reverse the conclusion. -/
noncomputable section
namespace Admission.Param
open Filter Topology

abbrev Curve := ℝ → ℝ
def zero : Curve := fun _ => 0
def one : Curve := fun _ => 1

/-- Right sides may belong to a larger class than matrix entries. -/
structure Regular (u : ℝ) where
  coef : Curve → Prop
  rhs : Curve → Prop
  c0 : coef zero
  c1 : coef one
  sub : ∀ {a b}, coef a → coef b → coef (fun t => a t - b t)
  add : ∀ {a b}, coef a → coef b → coef (fun t => a t + b t)
  mul : ∀ {a b}, coef a → coef b → coef (fun t => a t * b t)
  includeC : ∀ {a}, coef a → rhs a
  rightSub : ∀ {a b}, rhs a → rhs b → rhs (fun t => a t - b t)
  rightAdd : ∀ {a b}, rhs a → rhs b → rhs (fun t => a t + b t)
  rightMul : ∀ {a b}, coef a → rhs b → rhs (fun t => a t * b t)
  continuous : ∀ {a}, coef a → Continuous a
  stable : ∀ {a}, rhs a → 0 ≤ a u → ∀ᶠ t in 𝓝 u, 0 ≤ a t

variable {u : ℝ} {ι : Type} [DecidableEq ι]
abbrev Vars (ι : Type) := ι → ℝ

def bump (x : Vars ι) (i : ι) (z : ℝ) : Vars ι :=
  fun j => x j + if j = i then z else 0

structure Form (r : Regular u) (ι : Type) [DecidableEq ι] where
  run : ℝ → Vars ι → ℝ
  grad : ι → Curve
  row : ∀ i, r.coef (grad i)
  origin : r.rhs (fun t => run t (fun _ => 0))
  shift : ∀ t x i z, run t (bump x i z) = run t x + grad i t*z

namespace Form
variable {r : Regular u}

def constant (a : Curve) (h : r.rhs a) : Form r ι where
  run := fun t _ => a t
  grad := fun _ => zero
  row := fun _ => r.c0
  origin := h
  shift := by intros; simp [zero]

def coord (r : Regular u) (i : ι) : Form r ι where
  run := fun _ x => x i
  grad := fun j => if i = j then one else zero
  row := by intro j; split; exact r.c1; exact r.c0
  origin := r.includeC r.c0
  shift := by intros; simp only [bump]; split <;> simp [one,zero]

def sub (f g : Form r ι) : Form r ι where
  run := fun t x => f.run t x - g.run t x
  grad := fun j t => f.grad j t - g.grad j t
  row := fun j => r.sub (f.row j) (g.row j)
  origin := r.rightSub f.origin g.origin
  shift := by intros; rw [f.shift,g.shift]; ring

def add (f g : Form r ι) : Form r ι where
  run := fun t x => f.run t x + g.run t x
  grad := fun j t => f.grad j t + g.grad j t
  row := fun j => r.add (f.row j) (g.row j)
  origin := r.rightAdd f.origin g.origin
  shift := by intros; rw [f.shift,g.shift]; ring

def times (a : Curve) (h : r.coef a) (f : Form r ι) : Form r ι where
  run := fun t x => a t * f.run t x
  grad := fun j t => a t * f.grad j t
  row := fun j => r.mul h (f.row j)
  origin := r.rightMul h f.origin
  shift := by intros; rw [f.shift]; ring

def pivot (i : ι) (p f : Form r ι) :=
  times _ (p.row i) ((times _ (p.row i) f).sub (times _ (f.row i) p))

theorem pivot_iff (i : ι) (p f : Form r ι) (t : ℝ) (x : Vars ι)
    (h : p.grad i t ≠ 0) : 0 ≤ (pivot i p f).run t x ↔
    0 ≤ f.run t (bump x i (-p.run t x / p.grad i t)) := by
  have e : (pivot i p f).run t x =
      (p.grad i t)^2 * f.run t (bump x i (-p.run t x / p.grad i t)) := by
    rw [f.shift]
    simp only [pivot,sub,times]
    field_simp
    ring
  rw [e,mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero h)]

theorem pivot_shift (i : ι) (p f : Form r ι) (t : ℝ) (x : Vars ι) (z : ℝ) :
    (pivot i p f).run t (bump x i z) = (pivot i p f).run t x := by
  simp only [pivot,sub,times,p.shift,f.shift]
  ring

theorem tight (s : Finset (Form r ι)) (i : ι) (x : Vars ι)
    (h : ∀ f ∈ s, 0 ≤ f.run u x)
    (ne : ∃ f ∈ s, f.grad i u ≠ 0) :
    ∃ p, p.grad i u ≠ 0 ∧ ∀ f ∈ s, 0 ≤ (pivot i p f).run u x := by
  classical
  let a := s.filter (fun f => f.grad i u ≠ 0)
  have ha : a.Nonempty := by
    obtain ⟨p,hp,d⟩ := ne
    exact ⟨p, Finset.mem_filter.mpr ⟨hp,d⟩⟩
  obtain ⟨p,hp,m⟩ := a.exists_min_image (fun f => |-f.run u x / f.grad i u|) ha
  have d := (Finset.mem_filter.mp hp).2
  refine ⟨p,d,?_⟩
  intro f hf
  rw [pivot_iff _ _ _ _ _ d, f.shift]
  by_cases z : f.grad i u = 0
  · simpa only [z,zero_mul,add_zero] using h f hf
  have e := m f (Finset.mem_filter.mpr ⟨hf,z⟩)
  rw [abs_div (-(f.run u x)),abs_neg,abs_of_nonneg (h f hf)] at e
  have b := (le_div_iff₀ (abs_pos.mpr z)).mp e
  rw [mul_comm,←abs_mul] at b
  linarith [(abs_le.mp b).1]

def Supported (S : Finset ι) (x : Vars ι) : Prop :=
  ∀ j, j ∉ S → x j = 0

theorem erase (S : Finset ι) (i : ι) {x : Vars ι} (h : Supported (insert i S) x) :
    Supported S (bump x i (-x i)) := by
  intro j hj
  by_cases e : j = i
  · simp [bump,e]
  · simp [bump,e,h j (by simp [hj,e])]

theorem lift (S : Finset ι) (s : Finset (Form r ι)) (x : Vars ι)
    (support : Supported S x) (h : ∀ f ∈ s, 0 ≤ f.run u x) :
    ∀ᶠ t in 𝓝 u, ∃ y : Vars ι, Supported S y ∧ ∀ f ∈ s, 0 ≤ f.run t y := by
  classical
  induction S using Finset.induction_on generalizing s x with
  | empty =>
    have e : x = fun _ => 0 := funext (fun j => support j (by simp))
    subst x
    have z : ∀ᶠ t in 𝓝 u, ∀ f ∈ s, 0 ≤ f.run t (fun _ => 0) :=
      (eventually_all_finset s).mpr (fun f hf => r.stable f.origin (h f hf))
    exact z.mono (fun _ w => ⟨_,support,w⟩)
  | @insert i S _ ih =>
    have z := erase S i support
    by_cases ne : ∃ f ∈ s, f.grad i u ≠ 0
    · obtain ⟨p,d,m⟩ := tight s i x h ne
      have reduced : ∀ f ∈ s.image (pivot i p), 0 ≤ f.run u (bump x i (-x i)) := by
        intro f hf
        obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
        rw [pivot_shift]
        exact m g hg
      have near := (r.continuous (p.row i)).continuousAt.eventually_ne d
      filter_upwards [ih _ _ z reduced,near] with t w ht
      obtain ⟨y,small,ok⟩ := w
      refine ⟨bump y i (-p.run t y / p.grad i t),?_,?_⟩
      · intro j hj
        obtain ⟨ji,js⟩ := by simpa using hj
        simp [bump,ji,small j js]
      · exact fun f hf => (pivot_iff _ _ _ _ _ ht).mp
          (ok _ (Finset.mem_image_of_mem _ hf))
    · push Not at ne
      have red : ∀ f ∈ s, 0 ≤ f.run u (bump x i (-x i)) := by
        intro f hf
        simpa only [f.shift,ne f hf,zero_mul,add_zero] using h f hf
      filter_upwards [ih _ _ z red] with t w
      obtain ⟨y,j,v⟩ := w
      exact ⟨y,fun k e => j k (fun mem => e (Finset.mem_insert_of_mem mem)),v⟩

theorem comparisons [Fintype ι] (s : Finset (Form r ι)) (x : Vars ι) :
    ∀ᶠ t in 𝓝 u, ∃ y : Vars ι, ∀ f ∈ s, ∀ g ∈ s,
      f.run u x ≤ g.run u x → f.run t y ≤ g.run t y := by
  classical
  let good := (s ×ˢ s).filter (fun z => z.1.run u x ≤ z.2.run u x)
  let F := fun z : Form r ι × Form r ι => sub z.2 z.1
  have m : ∀ f ∈ good.image F, 0 ≤ f.run u x := by
    intro f hf
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hf
    exact sub_nonneg.mpr (Finset.mem_filter.mp hp).2
  filter_upwards [lift Finset.univ _ x (fun i h => False.elim (h (Finset.mem_univ i))) m] with t ht
  obtain ⟨y,_,v⟩ := ht
  refine ⟨y,?_⟩
  intro f hf g hg e
  have w : (f,g) ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf,hg⟩,e⟩
  exact sub_nonneg.mp (v _ (Finset.mem_image_of_mem F w))

end Form
end Admission.Param
