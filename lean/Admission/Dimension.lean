import Admission.PriceRank

/-! Match the dimension in the paper with the generator-count formulation.
The lower bound allows any finite carrier. The attaining table also satisfies
the capacity bound, whether or not its carrier size is minimal. -/
noncomputable section
namespace Admission.Game
open IntermediateField

variable {g h : Game} {σ : Type} [Fintype σ] {M : Machine σ} {P : σ → Row}

/-- Dimension of the actual price span of this particular optimal certificate. -/
theorem ProofRows.degree_le_dimension (z : h.ProofRows M P)
    (b : h.B = g.B) (d : h.D = g.D) (a : h.a = g.optimum)
    (rat : ∃ q : ℚ, (q:ℝ) = g.D) :
    (minpoly ℚ g.optimum).natDegree ≤
      Module.finrank ℚ (Submodule.span ℚ (Set.range M.price)) := by
  classical
  let W := Submodule.span ℚ (Set.range M.price)
  have : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range M.price)
  let bas := Module.finBasis ℚ W
  have sp (i : σ) : M.price i ∈ Submodule.span ℚ (Set.range (W.subtype ∘ bas)) := by
    rw [Set.range_comp, ← Submodule.map_span, bas.span_eq, Submodule.map_subtype_top]
    exact Submodule.subset_span (Set.mem_range_self i)
  simpa only [Fintype.card_fin] using z.degree_of_span _ sp b d a rat

/-- The minimum is witnessed by a bounded certificate over the simple extension. -/
theorem attained_dimension (g : Game) (rat : ∃ q : ℚ, (q:ℝ) = g.D) :
    ∃ (h : Game) (σ : Type) (_ : Fintype σ) (M : Machine σ) (P : σ → Row),
      h.B = g.B ∧ h.D = g.D ∧ h.a = g.optimum ∧
      Fintype.card σ ≤ g.sizeBound ∧ h.ProofRows M P ∧
      Module.finrank ℚ (Submodule.span ℚ (Set.range M.price)) =
        (minpoly ℚ g.optimum).natDegree := by
  classical
  obtain ⟨h,b,d,a,w⟩ := g.optimum_isLeast.1
  let K := ℚ⟮g.optimum⟯
  have dk : h.D ∈ K.toSubfield := by
    obtain ⟨q,eq⟩ := rat
    rw [d,←eq]
    exact SubfieldClass.ratCast_mem _ _
  have ak : h.a ∈ K.toSubfield := by
    rw [a]
    exact mem_adjoin_simple_self ℚ _
  obtain ⟨σ,fs,M,P,size,z,t,_⟩ := w.field_table dk ak
  refine ⟨h,σ,fs,M,P,b,d,a,?_,z,le_antisymm ?_ (z.degree_le_dimension b d a rat)⟩
  · simpa only [sizeBound,depth,b] using size
  let pb := adjoin.powerBasis (g.algebraic_optimum rat).isIntegral
  let φ : K →ₗ[ℚ] ℝ := K.val.toLinearMap
  let V := Submodule.span ℚ (Set.range (φ ∘ pb.basis))
  have : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range (φ ∘ pb.basis))
  have inc : Submodule.span ℚ (Set.range M.price) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change M.price i ∈ V
    unfold V
    rw [Set.range_comp,←Submodule.map_span,pb.basis.span_eq]
    exact Submodule.mem_map_of_mem (f := φ) (r := (⟨M.price i,t i⟩ : K)) (Submodule.mem_top)
  apply (Submodule.finrank_mono inc).trans
  simpa only [Fintype.card_fin,Set.finrank,V,pb,adjoin.powerBasis_dim] using
    (finrank_range_le_card (R := ℚ) (φ ∘ pb.basis))

end Admission.Game
