import Admission.Regular

/-! Finite sign tests for projecting simultaneous linear inequalities.
    The multiplier may occur in matrix entries. The span occurs only
    in the right-hand sides, preserving affine dependence under pivots. -/
noncomputable section
namespace Admission.Param
open Polynomial
structure Test where
  slope : ℚ[X]
  base : ℚ[X]

namespace Test

def run (f : Test) (a D : ℝ) := aeval a f.slope * D + aeval a f.base
def sub (f g : Test) : Test := ⟨f.slope-g.slope,f.base-g.base⟩
def times (k : ℚ[X]) (f : Test) : Test := ⟨k*f.slope,k*f.base⟩

theorem run_sub (f g : Test) (a D : ℝ) :
    (sub f g).run a D = f.run a D - g.run a D := by
  simp only [run,sub,map_sub]
  ring

theorem run_times (k : ℚ[X]) (f : Test) (a D : ℝ) :
    (times k f).run a D = aeval a k * f.run a D := by
  simp only [run,times,map_mul]
  ring

def Same (s : Finset Test) (u D v E : ℝ) :=
  ∀ k ∈ s, 0 ≤ k.run u D ↔ 0 ≤ k.run v E

end Test

structure LinearTest (ι : Type) [DecidableEq ι] where
  val : ℝ → ℝ → Vars ι → ℝ
  grad : ι → ℚ[X]
  bias : Test
  origin : ∀ a D, val a D (fun _ => 0) = bias.run a D
  shift : ∀ a D x i z, val a D (bump x i z) = val a D x + aeval a (grad i)*z

namespace LinearTest
variable {ι : Type} [DecidableEq ι]
open Form (Supported erase)

def constant (k : Test) : LinearTest ι where
  val := fun a D _ => k.run a D
  grad := fun _ => 0
  bias := k
  origin := fun _ _ => rfl
  shift := by intros; simp

def variableAt (i : ι) : LinearTest ι where
  val := fun _ _ x => x i
  grad := fun j => if i = j then 1 else 0
  bias := ⟨0,0⟩
  origin := by intros; simp [Test.run]
  shift := by intros; simp only [bump]; split <;> simp

def sub (f g : LinearTest ι) : LinearTest ι where
  val := fun a D x => f.val a D x - g.val a D x
  grad := fun i => f.grad i - g.grad i
  bias := f.bias.sub g.bias
  origin := by intros; rw [f.origin,g.origin,Test.run_sub]
  shift := by intros; rw [f.shift,g.shift,map_sub]; ring

def times (k : ℚ[X]) (f : LinearTest ι) : LinearTest ι where
  val := fun a D x => aeval a k * f.val a D x
  grad := fun i => k * f.grad i
  bias := f.bias.times k
  origin := by intros; rw [f.origin,Test.run_times]
  shift := by intros; rw [f.shift,map_mul]; ring

def add (f g : LinearTest ι) : LinearTest ι := f.sub (g.times (-1))

theorem val_add (f g : LinearTest ι) (a D : ℝ) (x : Vars ι) :
    (f.add g).val a D x = f.val a D x + g.val a D x := by
  simp [add,sub,times]

def pivot (i : ι) (p f : LinearTest ι) :=
  times (p.grad i) ((times (p.grad i) f).sub (times (f.grad i) p))

theorem pivot_iff (i : ι) (p f : LinearTest ι) (a D : ℝ) (x : Vars ι)
    (h : aeval a (p.grad i) ≠ 0) : 0 ≤ (pivot i p f).val a D x ↔
    0 ≤ f.val a D (bump x i (-p.val a D x / aeval a (p.grad i))) := by
  have e : (pivot i p f).val a D x =
      aeval a (p.grad i)^2 * f.val a D (bump x i (-p.val a D x / aeval a (p.grad i))) := by
    rw [f.shift]
    simp only [pivot,sub,times]
    field_simp
    ring
  rw [e,mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero h)]

theorem pivot_shift (i : ι) (p f : LinearTest ι) (a D : ℝ) (x : Vars ι) (z : ℝ) :
    (pivot i p f).val a D (bump x i z) = (pivot i p f).val a D x := by
  simp only [pivot,sub,times,p.shift,f.shift]
  ring

theorem nearest (s : Finset (LinearTest ι)) (i : ι) (a D : ℝ) (x : Vars ι)
    (ne : ∃ f ∈ s, 0 ≤ f.val a D x ∧ aeval a (f.grad i) ≠ 0) :
    ∃ p ∈ s, aeval a (p.grad i) ≠ 0 ∧
      ∀ f ∈ s, 0 ≤ f.val a D x → 0 ≤ (pivot i p f).val a D x := by
  classical
  let t := s.filter (fun f => 0 ≤ f.val a D x ∧ aeval a (f.grad i) ≠ 0)
  have h : t.Nonempty := by
    obtain ⟨p,hp,d⟩ := ne
    exact ⟨p, Finset.mem_filter.mpr ⟨hp,d⟩⟩
  obtain ⟨p,hp,m⟩ := t.exists_min_image (fun f => |-f.val a D x / aeval a (f.grad i)|) h
  have d := (Finset.mem_filter.mp hp).2.2
  refine ⟨p,(Finset.mem_filter.mp hp).1,d,?_⟩
  intro f hf v
  rw [pivot_iff _ _ _ _ _ _ d,f.shift]
  by_cases z : aeval a (f.grad i) = 0
  · simpa only [z,zero_mul,add_zero] using v
  have e := m f (Finset.mem_filter.mpr ⟨hf,v,z⟩)
  rw [abs_div (-(f.val a D x)),abs_neg,abs_of_nonneg v] at e
  have b := (le_div_iff₀ (abs_pos.mpr z)).mp e
  rw [mul_comm,←abs_mul] at b
  linarith [(abs_le.mp b).1]

/-- All weak inequalities true at x can be kept simultaneously. The test
    set does not depend on x or on either pair of numerical parameters. -/
theorem project (S : Finset ι) (s : Finset (LinearTest ι)) :
    ∃ cuts : Finset Test, ∀ a D b E, Test.Same cuts a D b E →
      ∀ x : Vars ι, Supported S x → ∃ y : Vars ι, Supported S y ∧
        ∀ f ∈ s, 0 ≤ f.val a D x → 0 ≤ f.val b E y := by
  classical
  induction S using Finset.induction_on generalizing s with
  | empty =>
    refine ⟨s.image bias,?_⟩
    intro a D b E k x h
    have e : x = fun _ => 0 := funext (fun j => h j (by simp))
    refine ⟨x,h,?_⟩
    intro f hf
    rw [e,f.origin,f.origin]
    exact (k _ (Finset.mem_image_of_mem _ hf)).mp
  | @insert i S _ ih =>
    let checks : LinearTest ι → Test := fun p => ⟨0,-(p.grad i)^2⟩
    let pairs := (s ×ˢ s).image (fun z => pivot i z.1 z.2)
    obtain ⟨pool,t⟩ := ih (s ∪ pairs)
    refine ⟨pool ∪ s.image checks,?_⟩
    intro a D b E k x h
    obtain ⟨y,small,v⟩ := t a D b E (fun j hj => k j (Finset.mem_union_left _ hj))
      _ (erase S i h)
    by_cases ne : ∃ f ∈ s, 0 ≤ f.val a D x ∧ aeval a (f.grad i) ≠ 0
    · obtain ⟨p,hp,d,m⟩ := nearest s i a D x ne
      have nz : aeval b (p.grad i) ≠ 0 := by
        intro e
        have ka := (k (checks p) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))).mpr
        have z := ka (by simp [checks,Test.run,e])
        simp only [checks,Test.run,map_zero,zero_mul,zero_add,map_neg,map_pow] at z
        linarith [sq_pos_of_ne_zero d]
      refine ⟨bump y i (-p.val b E y / aeval b (p.grad i)),?_,?_⟩
      · intro j hj
        obtain ⟨ji,js⟩ := by simpa using hj
        simp [bump,ji,small j js]
      intro f hf good
      apply (pivot_iff _ _ _ _ _ _ nz).mp
      apply v _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(p,f),Finset.mem_product.mpr ⟨hp,hf⟩,rfl⟩))
      rw [pivot_shift]
      exact m f hf good
    · push Not at ne
      refine ⟨y,fun j hj => small j (fun m => hj (Finset.mem_insert_of_mem m)),?_⟩
      intro f hf good
      apply v _ (Finset.mem_union_left _ hf)
      simpa only [f.shift,ne f hf good,zero_mul,add_zero] using good

end LinearTest
end Admission.Param
