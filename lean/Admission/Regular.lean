import Admission.Sensitivity
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.RingTheory.Algebraic.Defs

/-! Away from a rational, respectively algebraic, boundary, nonnegative
    affine, respectively polynomial, margins stay nonnegative locally. -/
noncomputable section
namespace Admission.Param
open Polynomial Filter Topology
variable {u : ℝ} {a b : Curve}

def RatConst (f : Curve) : Prop := ∃ q : ℚ, f = fun _ => (q:ℝ)
def RatAffine (f : Curve) : Prop := ∃ p q : ℚ, f = fun t => p*t + (q:ℝ)
def RatPoly (f : Curve) : Prop := ∃ p : ℚ[X], f = fun t => aeval t p

theorem unchanging (c : Continuous a) (unique : a u = 0 → ∀ t, a t = 0)
    (h : 0 ≤ a u) : ∀ᶠ t in 𝓝 u, 0 ≤ a t := by
  rcases lt_or_eq_of_le h with p | p
  · exact (continuousAt_const.eventually_lt c.continuousAt p).mono (fun _ t => t.le)
  exact Eventually.of_forall (fun t => (unique p.symm t).ge)

theorem RatConst.affine (h : RatConst a) : RatAffine a := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨0,q,by simp⟩

theorem RatAffine.stable (ne : ¬∃ q : ℚ, (q:ℝ) = u) (h : RatAffine a)
    (e : 0 ≤ a u) : ∀ᶠ t in 𝓝 u, 0 ≤ a t := by
  obtain ⟨p,q,rfl⟩ := h
  refine unchanging (by fun_prop) ?_ e
  intro z t
  by_cases v : p = 0
  · simpa only [v,Rat.cast_zero,zero_mul] using z
  exfalso
  apply ne
  refine ⟨-q/p,?_⟩
  rw [Rat.cast_div,Rat.cast_neg,div_eq_iff (by exact_mod_cast v : (p:ℝ) ≠ 0)]
  linarith

def affineFamily (ne : ¬∃ q : ℚ, (q:ℝ) = u) : Regular u where
  coef := RatConst
  rhs := RatAffine
  c0 := ⟨0,by simp; rfl⟩
  c1 := ⟨1,by simp; rfl⟩
  sub := by rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩; exact ⟨p-q,by simp⟩
  add := by rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩; exact ⟨p+q,by simp⟩
  mul := by rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩; exact ⟨p*q,by simp⟩
  includeC := RatConst.affine
  rightSub := by
    rintro _ _ ⟨p,q,rfl⟩ ⟨x,y,rfl⟩
    exact ⟨p-x,q-y,by funext t; push_cast; ring⟩
  rightAdd := by
    rintro _ _ ⟨p,q,rfl⟩ ⟨x,y,rfl⟩
    exact ⟨p+x,q+y,by funext t; push_cast; ring⟩
  rightMul := by
    rintro _ _ ⟨p,rfl⟩ ⟨x,y,rfl⟩
    exact ⟨p*x,p*y,by funext t; push_cast; ring⟩
  continuous := by rintro _ ⟨_,rfl⟩; exact continuous_const
  stable := RatAffine.stable ne

theorem RatPoly.id : RatPoly (fun t => t) := ⟨X,by simp⟩
theorem RatConst.poly (h : RatConst a) : RatPoly a := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨C q,by simp⟩
theorem RatPoly.sub (h : RatPoly a) (f : RatPoly b) : RatPoly (fun t => a t - b t) := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := f
  exact ⟨p-q,by simp⟩
theorem RatPoly.add (h : RatPoly a) (f : RatPoly b) : RatPoly (fun t => a t + b t) := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := f
  exact ⟨p+q,by simp⟩
theorem RatPoly.mul (h : RatPoly a) (f : RatPoly b) : RatPoly (fun t => a t * b t) := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := f
  exact ⟨p*q,by simp⟩
theorem RatPoly.continuous (h : RatPoly a) : Continuous a := by
  obtain ⟨p,rfl⟩ := h
  exact p.continuous_aeval

theorem RatPoly.stable (ne : ¬IsAlgebraic ℚ u) (h : RatPoly a)
    (e : 0 ≤ a u) : ∀ᶠ t in 𝓝 u, 0 ≤ a t := by
  refine unchanging h.continuous ?_ e
  obtain ⟨p,rfl⟩ := h
  intro w t
  have z : p = 0 := by_contra fun hn => ne ⟨p,hn,w⟩
  simp [z]

def polyFamily (ne : ¬IsAlgebraic ℚ u) : Regular u where
  coef := RatPoly
  rhs := RatPoly
  c0 := RatConst.poly ⟨0,by simp; rfl⟩
  c1 := RatConst.poly ⟨1,by simp; rfl⟩
  sub := RatPoly.sub
  add := RatPoly.add
  mul := RatPoly.mul
  includeC := fun h => h
  rightSub := RatPoly.sub
  rightAdd := RatPoly.add
  rightMul := RatPoly.mul
  continuous := RatPoly.continuous
  stable := RatPoly.stable ne

end Admission.Param
