import Admission.Device
import Admission.Turnover

/-! A non-purchasing state may refuse forever. Below B*D in the last
    column this is impossible at positive stock. -/
noncomputable section
namespace Admission.Game
variable {σ : Type} (g : Game) (M : Device σ)

def refusals (s : σ) : Set ℝ := {p | g.Price p ∧
  (p = 1 ∨ ¬(M.act s p = true ∧ 0 < M.stock s))}
def cutoff (s : σ) := sSup (g.refusals M s)

variable {g M} {s : σ} {p : ℝ}

theorem refuse_ne (g : Game) (M : Device σ) (s : σ) : (g.refusals M s).Nonempty :=
  ⟨1,⟨le_rfl,g.upper⟩,.inl rfl⟩

theorem refuse_bdd (g : Game) (M : Device σ) (s : σ) : BddAbove (g.refusals M s) :=
  ⟨g.D,fun _ e => e.1.2⟩

theorem cut_price (g : Game) (M : Device σ) (s : σ) : g.Price (g.cutoff M s) :=
  ⟨le_csSup (g.refuse_bdd M s) ⟨⟨le_rfl,g.upper⟩,.inl rfl⟩,
   csSup_le (g.refuse_ne M s) (fun _ e => e.1.2)⟩

theorem cut_empty (g : Game) (M : Device σ) (h : M.stock s = 0) :
    g.cutoff M s = g.D := by
  have e : g.D ∈ g.refusals M s :=
    ⟨⟨g.upper,le_rfl⟩,.inr (fun z => by have := z.2; omega)⟩
  exact le_antisymm (g.cut_price M s).2 (le_csSup (g.refuse_bdd M s) e)

theorem Least.refused (h : g.Least M s) (w : g.Lawful M)
    (hp : g.Price p) (no : ¬ (M.act s p = true ∧ 0 < M.stock s)) :
    g.Slope (g.future M s) p := by
  let j := M.step s (.bid p)
  have sj : M.stock j = M.stock s := (w.bid s p hp).trans (if_neg no)
  have e : g.Bounds (M.stock j) (g.skip (g.future M s) p) (M.policy j) := by
    rw [sj]
    intro x hx v hv
    have eq (z : Bool) : g.online (M.stock s) (M.policy s) (.bid p z :: v) =
        g.online (M.stock s) (M.policy j) v := by
      rw [online,M.residual,if_neg (show ¬ (M.policy s [] p = true ∧ 0 < M.stock s) from no)]
    have wait := h.bounds x hx (.bid p false :: v) ⟨hp,hv⟩
    rw [eq] at wait
    simp only [offline,Bool.false_eq_true,false_and,↓reduceIte] at wait
    simp only [skip]
    split
    · rename_i l
      have take := h.bounds (x+1) l (.bid p true :: v) ⟨hp,hv⟩
      rw [eq] at take
      simp only [offline,Nat.zero_lt_succ,and_self,↓reduceIte,Nat.add_sub_cancel] at take
      rw [←min_add_add_right]
      exact le_min wait (by linarith)
    · exact wait
  have f : g.Bounds (M.stock j) (g.future M s) (M.policy j) :=
    fun x hx v hv => (e x hx v hv).trans (add_le_add_left (g.skip_le _ _ _ hx) _)
  have u := (h.2 j sj f).trans (future_le e)
  intro x hx
  have a := u x hx.le
  rw [skip,if_pos hx] at a
  exact (le_sub_iff_add_le).mp (a.trans (min_le_right _ _))

theorem Least.slope (h : g.Least M s) (w : g.Lawful M) (t : 1 < g.cutoff M s) :
    g.Slope (g.future M s) (g.cutoff M s) := by
  intro x hx
  let c := g.future M s (x+1) - g.future M s x
  have u : g.cutoff M s ≤ max 1 c := by
    apply csSup_le (g.refuse_ne M s)
    rintro p ⟨hp,rfl | no⟩
    · exact le_max_left _ _
    · exact le_max_of_le_right (by unfold c; linarith [h.refused w hp no x hx])
  rcases le_max_iff.mp u with a | a
  · exact False.elim (t.not_ge a)
  · unfold c at a
    linarith

theorem Least.short (h : g.Least M s) (w : g.Lawful M) (d : 1 < g.D)
    (e : g.future M s g.B < g.B*g.D) : g.cutoff M s < g.D := by
  by_contra! f
  have z := (h.slope w (d.trans_le f)).segment (j := g.B) le_rfl
  linarith [mul_le_mul_of_nonneg_left f g.bpos.le,h.bounds.nn 0 (Nat.zero_le _)]

theorem Least.higher (h : g.Least M s) (w : g.Lawful M)
    (hp : g.Price p) (more : g.cutoff M s < p) :
    M.stock (M.step s (.bid p)) = M.stock s-1 ∧
    g.Bounds (M.stock s-1) (plus (g.future M s) (g.a*p)) (M.policy (M.step s (.bid p))) := by
  have yes : M.act s p = true ∧ 0 < M.stock s := by
    by_contra no
    exact more.not_ge (le_csSup (g.refuse_bdd M s) ⟨hp,.inr no⟩)
  refine ⟨(w.bid s p hp).trans (if_pos yes),?_⟩
  intro x hx v hv
  have r := h.bounds x hx (.bid p false :: v) ⟨hp,hv⟩
  rw [online,M.residual,if_pos (show M.policy s [] p = true ∧ 0 < M.stock s from yes)] at r
  simp only [offline,Bool.false_eq_true,false_and,↓reduceIte] at r
  unfold plus
  linarith

end Admission.Game
