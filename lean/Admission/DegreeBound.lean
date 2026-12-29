import Admission.Arithmetic
import Admission.PriceSpan

/-! The algebraic degree bound at any optimal certificate follows from
    local deformation of the prices, even for a non-vertex assignment. -/
noncomputable section
namespace Admission.Param.Atom
open Filter Topology PriceSpan

variable {σ : Type} {D u : ℝ} {B : ℕ} {T : σ → ℝ}

theorem rational (d : ∃ q : ℚ, (q:ℝ) = D) (F : ℝ →ₗ[ℚ] ℝ) : F D = D * F 1 := by
  obtain ⟨q,rfl⟩ := d
  have h := F.map_smul q 1
  simpa only [Rat.smul_def,mul_one] using h

theorem moved (d : ∃ q : ℚ, (q:ℝ) = D) (P : σ → Row)
    (t : ℝ) (F : ℝ →ₗ[ℚ] ℝ) (ne : F 1 ≠ 0)
    (mov : ∀ i, F (u*T i) = t * F (T i)) (z : Atom σ B) :
    value D t (fun i => F (T i) / F 1) (fun i x => F (P i x) / F 1) z =
      F (value D u T P z) / F 1 := by
  have e : F D / F 1 = D := by rw [rational d, mul_div_cancel_right₀ _ ne]
  cases z <;> simp only [value,map_zero,zero_div,div_self ne,e,map_add,
    add_div,mov,mul_div_assoc]

theorem shift [Fintype σ] {τ : Type} [Fintype τ] (p : τ → ℝ) (d : ∃ q : ℚ, (q:ℝ) = D)
    (large : Fintype.card τ < (minpoly ℚ u).natDegree) (T : σ → ℝ) (P : σ → Row)
    (span : ∀ i, T i ∈ Submodule.span ℚ (Set.range p))
    (B : ℕ) : ∀ᶠ t in 𝓝 u, ∃ U Q, Ordered B D u T P D t U Q := by
  obtain ⟨f,c,start,ne,zp⟩ := perturb p u large
  have eq (t : ℝ) (i : σ) : f t (u*T i) = t * f t (T i) :=
    compatible p u t _ (zp t) _ (span i)
  let v (t x : ℝ) := f t x / f t 1
  have st (x) : v u x = x := by
    unfold v
    rw [start x, mul_div_cancel_left₀ _ ne]
  have cv (x) : ContinuousAt (fun t => v t x) u :=
    (c x).continuousAt.div (c 1).continuousAt ne
  let V : Atom σ B → ℝ := value D u T P
  have z : ∀ᶠ t in 𝓝 u, ∀ i j, V i ≤ V j → v t (V i) ≤ v t (V j) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases lt : V i < V j
    · have k := (cv (V i)).eventually_lt (cv (V j)) (by simpa only [st])
      exact k.mono (fun _ h _ => h.le)
    exact Eventually.of_forall (fun _ h => le_of_eq (congrArg _ (le_antisymm h (le_of_not_gt lt))))
  filter_upwards [z,(c 1).continuousAt.eventually_ne ne] with t good hn
  refine ⟨fun i => v t (T i), fun i x => v t (P i x),?_⟩
  intro i j h
  unfold v
  rw [moved d P t _ hn (eq t), moved d P t _ hn (eq t)]
  exact good i j h

end Admission.Param.Atom

namespace Admission.Game
open Param Filter Topology
variable {g h : Game} {σ : Type} [Fintype σ] {M : Machine σ} {P : σ → Row}

theorem ProofRows.degree_of_span (w : h.ProofRows M P)
    {τ : Type} [Fintype τ] (p : τ → ℝ)
    (span : ∀ i, M.price i ∈ Submodule.span ℚ (Set.range p))
    (b : h.B = g.B) (d : h.D = g.D) (a : h.a = g.optimum)
    (rat : ∃ q : ℚ, (q:ℝ) = g.D) :
    (minpoly ℚ g.optimum).natDegree ≤ Fintype.card τ := by
  by_contra! large
  have gt : 1 < h.a := by
    rcases lt_or_eq_of_le h.ratio with ht | ht
    · exact ht
    have deg : (minpoly ℚ g.optimum).natDegree ≤ 1 := by
      rw [←a,←ht]
      have z : Polynomial.aeval (1:ℝ) (Polynomial.X - Polynomial.C (1:ℚ)) = 0 := by simp
      simpa only [Polynomial.natDegree_X_sub_C] using Polynomial.natDegree_le_natDegree
        (minpoly.min ℚ (1:ℝ) (Polynomial.monic_X_sub_C 1) z)
    have pos : 0 < Fintype.card τ := by
      by_contra! empty
      have _ : IsEmpty τ := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero empty)
      have zero := span M.start
      have no : Set.range p = ∅ := Set.eq_empty_of_forall_notMem (by
        rintro _ ⟨x,rfl⟩
        exact isEmptyElim x)
      rw [no,Submodule.span_empty,Submodule.mem_bot] at zero
      linarith [(w.physical.legal M.start).1]
    omega
  rw [←d] at rat
  rw [←a] at large
  have z := Atom.shift p rat large M.price P span h.B
  obtain ⟨l,r,hlr,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp z
  obtain ⟨t,lo,hi⟩ := exists_between (max_lt gt hlr.1)
  obtain ⟨U,Q,y⟩ := s (show t ∈ Set.Ioo l r from ⟨(max_lt_iff.mp lo).2,hi.trans hlr.2⟩)
  let f : Game := {h with a := t, ratio := ((max_lt_iff.mp lo).1).le}
  have v : f.Achievable := ⟨_,(w.adjust (h := f) rfl y).correct⟩
  exact hi.not_ge (a.le.trans (g.optimum_isLeast.2 ⟨f,b,d,rfl,v⟩))

theorem ProofRows.degree (w : h.ProofRows M P)
    (b : h.B = g.B) (d : h.D = g.D) (a : h.a = g.optimum)
    (rat : ∃ q : ℚ, (q:ℝ) = g.D) :
    (minpoly ℚ g.optimum).natDegree ≤ Fintype.card σ :=
  w.degree_of_span M.price (fun i => Submodule.subset_span (Set.mem_range_self i)) b d a rat

theorem degree_bound (g : Game) (rat : ∃ q : ℚ, (q:ℝ) = g.D) :
    (minpoly ℚ g.optimum).natDegree ≤ (g.B+1)*2^(4*g.B*g.B+g.B+1) := by
  classical
  obtain ⟨h,b,d,a,v⟩ := g.optimum_isLeast.1
  obtain ⟨S,size,c⟩ := v.certified
  obtain ⟨N,z⟩ := c.machine
  apply (z.degree b d a rat).trans
  rw [Fintype.card_coe,←b]
  exact size

end Admission.Game
