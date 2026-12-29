import Admission.QuinticExact
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Field.ZMod
import Admission.Regular
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.ComputeDegree

noncomputable section
namespace Admission.Game.Four
open Polynomial

abbrev F := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def whole (R : Type) [CommRing R] : R[X] := X^5 +
  (13*X^4+65*X^3-52*X^2-1056*X-1392)

theorem whole_monic (R : Type) [CommRing R] [Nontrivial R] : (whole R).Monic := by
  apply monic_X_pow_add
  compute_degree!

theorem whole_deg (R : Type) [CommRing R] [Nontrivial R] : (whole R).natDegree = 5 := by
  unfold whole
  compute_degree!

theorem whole_map (R : Type) [CommRing R] : (whole ℤ).map (algebraMap ℤ R) = whole R := by
  simp [whole]

theorem linear : ∀ x : F, x^5+(13*x^4+65*x^3-52*x^2-1056*x-1392) ≠ 0 := by
  decide +kernel

def d₁ (u : F) := 13-u
def d₂ (u v : F) := 65-v-u*d₁ u
def d₃ (u v : F) := -52-u*d₂ u v-v*d₁ u
def r₁ (u v : F) := -1056-u*d₃ u v-v*d₂ u v
def r₀ (u v : F) := -1392-v*d₃ u v

theorem quadratic : ∀ u v : F, ¬(r₁ u v = 0 ∧ r₀ u v = 0) := by
  decide +kernel

theorem division (u v : F) : whole F -
    (X^2+C u*X+C v)*(X^3+C (d₁ u)*X^2+C (d₂ u v)*X+C (d₃ u v)) =
      C (r₁ u v)*X+C (r₀ u v) := by
  unfold whole r₁ r₀ d₃ d₂ d₁
  simp only [map_sub,map_neg,map_mul,map_ofNat]
  ring

theorem no_short (p : F[X]) (m : p.Monic) (l : 0 < p.natDegree)
    (h : p.natDegree ≤ 2) (d : p ∣ whole F) : False := by
  rcases show p.natDegree = 1 ∨ p.natDegree = 2 by omega with u | u
  · rw [m.eq_X_add_C u,←sub_neg_eq_add,←C_neg,dvd_iff_isRoot] at d
    apply linear (-(p.coeff 0))
    simpa [Polynomial.IsRoot,whole] using d
  have e : p = X^2+C (p.coeff 1)*X+C (p.coeff 0) := by
    have a := m.coeff_natDegree
    rw [u] at a
    have f := p.as_sum_range_C_mul_X_pow
    rw [u] at f
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,zero_add,pow_zero,
      mul_one,pow_one,a,C_1,one_mul] at f
    exact f.trans (by ring)
  let v := p.coeff 1
  let w := p.coeff 0
  have r : p ∣ C (r₁ v w)*X+C (r₀ v w) := by
    rw [←division]
    exact dvd_sub d (dvd_mul_of_dvd_left (dvd_of_eq e) _)
  have z : C (r₁ v w)*X+C (r₀ v w) = 0 := by
    by_contra ne
    have f := (natDegree_le_of_dvd r ne).trans natDegree_linear_le
    omega
  apply quadratic v w
  have b := congrArg (fun q : F[X] => q.coeff 1) z
  have c := congrArg (fun q : F[X] => q.coeff 0) z
  exact ⟨by simpa [coeff_C_mul_X, coeff_C] using b,by simpa [coeff_C_mul_X, coeff_C] using c⟩

theorem int_irr : Irreducible (whole ℤ) := by
  have w : whole ℤ ≠ 1 := by
    intro e
    have r := whole_deg ℤ
    rw [e,natDegree_one] at r
    contradiction
  rw [(whole_monic ℤ).irreducible_iff_lt_natDegree_lt w]
  intro p m f d
  rw [whole_deg, Finset.mem_Ioc] at f
  let φ := algebraMap ℤ F
  have t := Polynomial.map_dvd φ d
  rw [show φ = algebraMap ℤ F from rfl,whole_map] at t
  apply no_short _ (m.map φ) _ _ t
  · rw [m.natDegree_map]
    exact f.1
  · rw [m.natDegree_map]
    exact f.2

theorem rat_irr : Irreducible (whole ℚ) := by
  rw [←whole_map]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (whole_monic ℤ).isPrimitive).mp int_irr

theorem degree_five (g : Game) (b : g.B = 4) (d : g.D = 6) :
    (minpoly ℚ g.optimum).natDegree = 5 := by
  obtain ⟨x,s⟩ := exists_solution
  rw [s.opt b d]
  have z : aeval x (whole ℚ) = 0 := by
    simp [whole,map_ofNat]
    convert s.root using 1
    unfold poly
    ring
  rw [← minpoly.eq_of_irreducible_of_monic rat_irr z (whole_monic ℚ)]
  exact whole_deg ℚ

end Admission.Game.Four
