import Admission.DegreeBound
import Admission.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Sharp arithmetic content of the optimal threshold tables. -/
namespace Admission.Game
open IntermediateField

/-- Number of generators over the rationals for all threshold entries of
    one optimal certificate, allowing arbitrary finite table size. -/
def priceRanks (g : Game) : Set ℕ := {d | ∃ (h : Game) (σ : Type) (_ : Fintype σ)
    (M : Machine σ) (P : σ → Row) (p : Fin d → ℝ),
    h.B = g.B ∧ h.D = g.D ∧ h.a = g.optimum ∧ h.ProofRows M P ∧
    ∀ i, M.price i ∈ Submodule.span ℚ (Set.range p)}

theorem exact_price_rank (g : Game) (rat : ∃ q : ℚ, (q:ℝ) = g.D) :
    IsLeast g.priceRanks (minpoly ℚ g.optimum).natDegree := by
  classical
  constructor
  · obtain ⟨h,b,d,a,w⟩ := g.optimum_isLeast.1
    let K := ℚ⟮g.optimum⟯
    have dk : h.D ∈ K.toSubfield := by
      obtain ⟨q,eq⟩ := rat
      rw [d,←eq]
      exact SubfieldClass.ratCast_mem _ _
    have ak : h.a ∈ K.toSubfield := by
      rw [a]
      exact mem_adjoin_simple_self ℚ _
    obtain ⟨σ,fs,M,P,_,z,t,_⟩ := w.field_table dk ak
    let bas := (adjoin.powerBasis (g.algebraic_optimum rat).isIntegral).basis
    rw [←adjoin.powerBasis_dim (g.algebraic_optimum rat).isIntegral]
    let φ : K →ₗ[ℚ] ℝ := K.val.toLinearMap
    refine ⟨h,σ,fs,M,P,φ ∘ bas,b,d,a,z,?_⟩
    intro i
    rw [Set.range_comp,←Submodule.map_span,bas.span_eq]
    exact Submodule.mem_map_of_mem (f := φ) (r := (⟨M.price i,t i⟩ : K)) (Submodule.mem_top)
  · rintro d ⟨h,σ,fs,M,P,p,b,v,a,z,t⟩
    simpa only [Fintype.card_fin] using z.degree_of_span p t b v a rat

end Admission.Game
