import Admission.Region

/-! Real algebra on finite sign cells. Each candidate for the last
    feasible span is a zero of an affine test with nonvanishing slope. -/
noncomputable section
namespace Admission.Param.Test
open Polynomial Filter Topology

def root (k : Test) (a : ℝ) := -aeval a k.base / aeval a k.slope
def proper (k : Test) (a : ℝ) := aeval a k.slope ≠ 0

def vanishes (k : Test) := -(k.slope^2)
def plug (k f : Test) := (k.slope*f.base - f.slope*k.base)*k.slope
def orderTest (k f : Test) :=
  (k.base*f.slope - f.base*k.slope)*(k.slope*f.slope)
def unitSpan : Test := ⟨1,-1⟩

variable {s : Finset Test} {a b D : ℝ} {k f : Test}

theorem zero_iff (p : k.proper a) : k.run a D = 0 ↔ D = k.root a := by
  rw [run,root,eq_div_iff p]
  constructor <;> intro h <;> linarith

theorem unit_iff : 0 ≤ unitSpan.run a D ↔ 1 ≤ D := by
  simp [unitSpan,run]

theorem vert : 0 ≤ aeval a k.vanishes ↔ ¬ k.proper a := by
  simp only [vanishes,map_neg,map_pow,proper,ne_eq,not_not]
  constructor
  · intro v
    by_contra w
    linarith [sq_pos_of_ne_zero w]
  · intro v
    simp [v]

theorem plug_iff (p : k.proper a) :
    0 ≤ aeval a (k.plug f) ↔ 0 ≤ f.run a (k.root a) := by
  have e : aeval a (k.plug f) = f.run a (k.root a) * aeval a k.slope ^ 2 := by
    simp only [plug,run,root,map_mul,map_sub]
    unfold proper at p
    field_simp
    ring
  rw [e,mul_nonneg_iff_of_pos_right (sq_pos_of_ne_zero p)]

theorem order_iff (p : k.proper a) (q : f.proper a) :
    0 ≤ aeval a (k.orderTest f) ↔ k.root a ≤ f.root a := by
  have e : aeval a (k.orderTest f) =
      (f.root a - k.root a) * (aeval a k.slope * aeval a f.slope) ^ 2 := by
    simp only [orderTest,root,map_mul,map_sub]
    unfold proper at p q
    field_simp
    ring
  rw [e,mul_nonneg_iff_of_pos_right (sq_pos_of_ne_zero (mul_ne_zero p q)),sub_nonneg]

def partition (s : Finset Test) : Finset ℚ[X] := by
  classical
  exact s.image vanishes ∪
    (s ×ˢ s).image (fun x => plug x.1 x.2) ∪
    (s ×ˢ s).image (fun x => orderTest x.1 x.2)

def Match (l : Finset ℚ[X]) (a b : ℝ) :=
  ∀ k ∈ l, (0 ≤ aeval a k ↔ 0 ≤ aeval b k)

theorem Match.symm {l : Finset ℚ[X]} (w : Match l a b) : Match l b a :=
  fun t h => (w t h).symm

theorem Match.valid (w : Match (partition s) a b) (h : k ∈ s) (p : k.proper a) : k.proper b := by
  classical
  have z := w (vanishes k) (by
    unfold partition
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)))
  rw [vert,vert] at z
  exact of_not_not (fun v => z.mpr v p)

theorem Match.transport (w : Match (partition s) a b) (h : k ∈ s) (p : k.proper a) :
    Same s a (k.root a) b (k.root b) := by
  classical
  intro f hf
  rw [←plug_iff p,←plug_iff (w.valid h p)]
  apply w
  unfold partition
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(k,f),Finset.mem_product.mpr ⟨h,hf⟩,rfl⟩))

theorem Match.order (w : Match (partition s) a b) (h : k ∈ s) (p : k.proper a)
    (j : f ∈ s) (q : f.proper a) :
    (k.root a ≤ f.root a ↔ k.root b ≤ f.root b) := by
  classical
  rw [←order_iff p q,←order_iff (w.valid h p) (w.valid j q)]
  apply w
  unfold partition
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(k,f),Finset.mem_product.mpr ⟨h,j⟩,rfl⟩)

/-- When the point does not lie on a proper zero, a small increase
    of its last coordinate changes none of the finitely many signs. -/
theorem raise (h : ¬∃ k ∈ s, k.proper a ∧ D = k.root a) :
    ∃ E : ℝ, D < E ∧ Same s a D a E := by
  have near : ∀ᶠ E in 𝓝 D, Same s a D a E := by
    apply (eventually_all_finset s).mpr
    intro k hk
    by_cases z : k.proper a
    · have nz : k.run a D ≠ 0 := fun e => h ⟨k,hk,z,(zero_iff z).mp e⟩
      have c : Continuous (k.run a) := by unfold run; fun_prop
      rcases lt_or_gt_of_ne nz with t|t
      · exact (c.continuousAt.eventually_lt continuousAt_const t).mono
          (fun _ q => iff_of_false t.not_ge q.not_ge)
      · exact (continuousAt_const.eventually_lt c.continuousAt t).mono
          (fun _ q => iff_of_true t.le q.le)
    · have vanish := not_not.mp z
      exact Eventually.of_forall (fun E => by simp [run,vanish])
  obtain ⟨l,r,b,g⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  obtain ⟨E,lt,le⟩ := exists_between b.2
  exact ⟨E,lt,g (show E ∈ Set.Ioo l r from ⟨b.1.trans lt,le⟩)⟩

end Admission.Param.Test
