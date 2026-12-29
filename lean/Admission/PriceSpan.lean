import Admission.Regular
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Instances.Matrix
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! Deform multiplication by a scalar on the rational span of a finite
    family of prices. The compressed multiplication matrix has size at
    most the number of prices. No vertex enumeration is needed. -/
noncomputable section
namespace Admission.PriceSpan
open Polynomial Matrix Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem dual (p : ι → ℝ) (h : LinearIndependent ℚ p) :
    ∃ d : ι → ℝ →ₗ[ℚ] ℚ, ∀ i j, d j (p i) = if i = j then 1 else 0 := by
  obtain ⟨q,e⟩ := LinearMap.exists_leftInverse_of_injective
    (Finsupp.linearCombination ℚ p) (linearIndependent_iff_ker.mp h)
  refine ⟨fun j => (Finsupp.lapply j).comp q,?_⟩
  intro i j
  have v := DFunLike.congr_fun e (Finsupp.single i 1)
  simp only [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,
    LinearMap.id_apply] at v
  change q (p i) j = _
  rw [v,Finsupp.single_apply]

def pencil (M : Matrix ι ι ℚ) (t : ℝ) : Matrix ι ι ℝ :=
  scalar ι t - M.map (algebraMap ℚ ℝ)

theorem continuous_pencil (M : Matrix ι ι ℚ) : Continuous (pencil M) := by
  apply continuous_matrix
  intro i j
  simp only [pencil,Matrix.sub_apply,scalar_apply,diagonal_apply]
  split <;> fun_prop

theorem nonsingular (M : Matrix ι ι ℚ) (u : ℝ)
    (large : Fintype.card ι < (minpoly ℚ u).natDegree) : (pencil M u).det ≠ 0 := by
  intro z
  have w : aeval u M.charpoly = 0 := by
    rw [aeval_def,←eval_map,←Matrix.charpoly_map,Matrix.eval_charpoly]
    exact z
  have bound := Polynomial.natDegree_le_natDegree (minpoly.min ℚ u M.charpoly_monic w)
  rw [charpoly_natDegree_eq_dim] at bound
  exact large.not_ge bound

def compressed (u : ℝ) (p : ι → ℝ) (d : ι → ℝ →ₗ[ℚ] ℚ) : Matrix ι ι ℚ :=
  Matrix.of fun i j => d j (u * p i)

def correction (M : Matrix ι ι ℚ) (u : ℝ) (p : ι → ℝ) (t : ℝ) : ι → ℝ :=
  (pencil M t).cramer (fun i => (u-t)*p i)

def changeOfValues (M : Matrix ι ι ℚ) (u : ℝ) (p : ι → ℝ)
    (d : ι → ℝ →ₗ[ℚ] ℚ) (t : ℝ) : ℝ →ₗ[ℚ] ℝ where
  toFun x := (pencil M t).det*x + ∑ i, (d i x : ℝ) * correction M u p t i
  map_add' := by
    intros
    simp only [map_add,Rat.cast_add,add_mul,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' := by
    intros
    simp only [map_smul, RingHom.id_apply]
    simp only [Rat.smul_def,Rat.cast_mul,
      Rat.cast_id,mul_assoc,mul_add,Finset.mul_sum]
    ring

theorem continuous_change (M : Matrix ι ι ℚ) (u : ℝ) (p : ι → ℝ)
    (d : ι → ℝ →ₗ[ℚ] ℚ) (x : ℝ) :
    Continuous (fun t => changeOfValues M u p d t x) := by
  have h := continuous_pencil M
  have g : Continuous (correction M u p) :=
    h.matrix_cramer (continuous_pi fun _ => by fun_prop)
  change Continuous (fun t => (pencil M t).det*x +
    ∑ i, (d i x : ℝ) * correction M u p t i)
  exact (h.matrix_det.mul continuous_const).add (continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).comp g))

theorem initial (M : Matrix ι ι ℚ) (u : ℝ) (p : ι → ℝ)
    (d : ι → ℝ →ₗ[ℚ] ℚ) (x : ℝ) :
    changeOfValues M u p d u x = (pencil M u).det*x := by
  have h : (fun i => (u-u)*p i) = (0 : ι → ℝ) := by ext; simp
  have z : correction M u p u = 0 := by unfold correction; rw [h,map_zero]
  simp [changeOfValues,z]

theorem intertwine (u : ℝ) (p : ι → ℝ) (d : ι → ℝ →ₗ[ℚ] ℚ)
    (hd : ∀ i j, d j (p i) = if i = j then 1 else 0) (t : ℝ) (i : ι) :
    let F := changeOfValues (compressed u p d) u p d t
    F (u*p i) = t * F (p i) := by
  let M := compressed u p d
  let c := correction M u p t
  have h : pencil M t *ᵥ c = (pencil M t).det • (fun j => (u-t)*p j) :=
    Matrix.mulVec_cramer _ _
  unfold pencil at h
  rw [sub_mulVec,scalar_apply] at h
  have v := congrFun h i
  simp only [Pi.sub_apply,mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at v
  have e : (∑ j, (d j (p i) : ℝ)*c j) = c i := by
    rw [Finset.sum_eq_single i]
    · simp [hd]
    · intro j _ ne
      simp [hd,Ne.symm ne]
    · simp
  change (pencil M t).det * (u*p i) + (∑ j, (d j (u*p i) : ℝ)*c j) =
    t * ((pencil M t).det * p i + ∑ j, (d j (p i) : ℝ)*c j)
  rw [e]
  change t * c i - (∑ j, (d j (u*p i) : ℝ)*c j) =
    (pencil M t).det * ((u-t)*p i) at v
  linarith only [v]

omit [Fintype ι] [DecidableEq ι] in
theorem compatible (p : ι → ℝ) (u t : ℝ) (F : ℝ →ₗ[ℚ] ℝ)
    (eq : ∀ i, F (u*p i) = t * F (p i)) (x : ℝ) (hx : x ∈ Submodule.span ℚ (Set.range p)) :
    F (u*x) = t * F x := by
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    exact eq i
  | zero => simp
  | add x y _ _ a b => rw [mul_add,map_add,map_add,a,b,mul_add]
  | smul c x _ e =>
    rw [mul_smul_comm,map_smul,e,map_smul,mul_smul_comm]

/-- A family of rational-linear maps, continuous in the parameter at u
    for each fixed input, can move the multiplier on all these prices. -/
theorem perturb {σ : Type} [Fintype σ] (T : σ → ℝ) (u : ℝ)
    (large : Fintype.card σ < (minpoly ℚ u).natDegree) :
    ∃ f : ℝ → ℝ →ₗ[ℚ] ℝ, (∀ x, Continuous (fun t => f t x)) ∧
      (∀ x, f u x = f u 1 * x) ∧ f u 1 ≠ 0 ∧
      ∀ t i, f t (u*T i) = t * f t (T i) := by
  classical
  obtain ⟨κ,e,inj,span,ind⟩ := exists_linearIndependent' ℚ T
  let _ := Fintype.ofInjective e inj
  let p := T ∘ e
  obtain ⟨d,hd⟩ := dual p ind
  let M := compressed u p d
  have hn := nonsingular M u ((Fintype.card_le_of_injective e inj).trans_lt large)
  refine ⟨changeOfValues M u p d, continuous_change M u p d,?_,?_,?_⟩
  · intro x
    simp only [initial,mul_one]
  · rwa [initial,mul_one]
  intro t i
  apply compatible p u t _ (intertwine u p d hd t)
  unfold p
  rw [span]
  exact Submodule.subset_span (Set.mem_range_self i)

end Admission.PriceSpan
