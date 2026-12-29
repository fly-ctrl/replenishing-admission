import Admission.Scale
import Mathlib.Data.Finset.Max

/-! A finite rank for the price cap. A block either spends a power of scale
or crosses a mark of an interior balance. -/
namespace Admission.Game
open Finset
variable (g : Game)
noncomputable def cut (h : ℝ) : Finset ℕ :=
  (range (g.B-1)).filter (fun i => g.mark (i+1) < h)
noncomputable def levels (h : ℝ) : Finset ℝ :=
  insert 1 (insert (h/g.scale) ((g.cut h).image fun i => g.mark (i+1)))
theorem levels_ne (h : ℝ) : (g.levels h).Nonempty := ⟨1, mem_insert_self _ _⟩
noncomputable def next (h : ℝ) := (g.levels h).max' (g.levels_ne h)

theorem cut_size (h : ℝ) : (g.cut h).card ≤ g.B-1 :=
  le_trans (card_le_card (filter_subset _ _)) (by rw [card_range])

theorem next_one (h : ℝ) : 1 ≤ g.next h :=
  le_max' (g.levels h) _ (mem_insert_self _ _)
theorem next_scaled (h : ℝ) : h/g.scale ≤ g.next h :=
  le_max' (g.levels h) _ (mem_insert_of_mem (mem_insert_self _ _))
theorem next_mark {n : ℕ} {h : ℝ} (hn : 0 < n) (hb : n < g.B) (lt : g.mark n < h) :
    g.mark n ≤ g.next h := by
  apply le_max' (g.levels h)
  refine mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨n-1, ?_, ?_⟩))
  · exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      by rw [show n-1+1=n by omega]; exact lt⟩
  · rw [show n-1+1=n by omega]

theorem next_le {h : ℝ} (hp : g.Price h) : g.next h ≤ h := by
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact hp.1
  rcases mem_insert.mp hy with rfl | hy
  · exact (div_le_iff₀ g.scale_pos).mpr
      (le_mul_of_one_le_right (by linarith [hp.1] : 0 ≤ h) g.scale_one)
  obtain ⟨i, v, rfl⟩ := mem_image.mp hy
  exact (mem_filter.mp v).2.le

theorem next_price {h : ℝ} (hp : g.Price h) : g.Price (g.next h) :=
  ⟨g.next_one _, (g.next_le hp).trans hp.2⟩

theorem cut_mono {h u : ℝ} (le : u ≤ h) : g.cut u ⊆ g.cut h := by
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans_le le⟩

theorem next_progress {h : ℝ} {l : ℕ} (hp : g.Price h) (hh : 1 < h)
    (b : h ≤ g.scale^l) :
    ∃ j, g.next h ≤ g.scale^j ∧
      j + (g.cut (g.next h)).card < l + (g.cut h).card := by
  have ne := g.next_le hp
  have sub := g.cut_mono ne
  cases l with
  | zero => simp only [pow_zero] at b; exact False.elim (hh.not_ge b)
  | succ l =>
    have f : (g.cut (g.next h)).card ≤ (g.cut h).card := card_le_card sub
    have mem : g.next h ∈ g.levels h := max'_mem _ _
    rcases mem_insert.mp mem with e | m
    · exact ⟨l, e.le.trans (one_le_pow₀ g.scale_one), by omega⟩
    rcases mem_insert.mp m with e | m
    · rw [pow_succ] at b
      exact ⟨l, e.le.trans ((div_le_iff₀ g.scale_pos).mpr b), by omega⟩
    obtain ⟨i,ci,eq⟩ := mem_image.mp m
    have lt : (g.cut (g.next h)).card < (g.cut h).card := by
      apply card_lt_card
      refine (ssubset_iff_of_subset sub).mpr ⟨i,ci,?_⟩
      intro q
      exact (mem_filter.mp q).2.ne eq
    exact ⟨l+1,ne.trans b,by omega⟩

theorem Normal.next_bound {g : Game} {n : ℕ} {P Q : Row} {t h : ℝ}
    (m : g.Normal n P t Q) (w : g.Root) (hn : 0 < n) (hb : n < g.B)
    (cap : g.Upper P h) (hp : g.Price h) (mh : g.mark n < h) :
    t ≤ g.next h := by
  let u := max t h
  have tu : t ≤ u := le_max_left _ _
  have hu : h ≤ u := le_max_right _ _
  have up : g.Price u := ⟨hp.1.trans hu, max_le m.price.2 hp.2⟩
  have b : g.Upper Q u :=
    fun i hi => m.cap i u ((cap i hi).trans (add_le_add_right hu _)) tu
  rcases m.contract w hb.le up tu b with v | v
  · exact v.trans (g.next_mark hn hb mh)
  have s : t*g.scale ≤ u := by
    rw [scale, ← mul_div_assoc]
    apply (div_le_iff₀ (show (0:ℝ) < g.B + 1 by positivity)).mpr
    linarith
  rcases le_total t h with e | e
  · rw [show u = h from max_eq_right e] at s
    exact ((le_div_iff₀ g.scale_pos).mpr s).trans (g.next_scaled h)
  rw [show u = t from max_eq_left e] at s
  have i : g.scale ≤ 1 := le_of_mul_le_mul_left (by rw [mul_one]; exact s)
    (show 0 < t by linarith [m.price.1])
  have z := w.scale_bound
  rw [le_antisymm i g.scale_one, one_pow] at z
  exact (m.price.2.trans z).trans (g.next_one h)

end Admission.Game
