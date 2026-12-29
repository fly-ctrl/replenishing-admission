import Admission.Cuts

/-! Endpoints of the forced transitions of an arbitrary finite device.
    The relaxed purchase inequality with an idle comparator is enough here. -/
noncomputable section
namespace Admission.Game
open Finset
variable {σ : Type} [Fintype σ] {g : Game} {M : Device σ} {s : σ}

theorem Lawful.begin (w : g.Lawful M) (u : g.Competitive (M.policy M.start)) :
    ∃ s, M.stock s = g.B ∧ g.Least M s ∧ g.Below (g.future M s) (flat 0) :=
  select_least w.init (g.root_bounds u)

theorem Least.up (h : g.Least M s) (w : g.Lawful M) :
    ∃ j, M.stock j = g.refill (M.stock s) ∧ g.Least M j ∧
    g.Below (g.future M j) (topup (g.future M s)) := by
  have e := h.bounds.fill
  rw [M.residual] at e
  exact select_least (w.fill s) e

theorem Least.down (h : g.Least M s) (w : g.Lawful M) (short : g.cutoff M s < g.D) :
    ∃ j, M.stock j = M.stock s-1 ∧ g.Least M j ∧
    g.Below (g.future M j) (plus (g.future M s) (g.a*g.cutoff M s)) := by
  classical
  let A := univ.filter (fun j => M.stock j = M.stock s-1 ∧ g.Least M j)
  let I := range (g.B+1)
  have ne : I.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  let diff := fun (j : σ) x => g.future M j x - g.future M s x
  let bill := fun j => I.sup' ne (diff j)
  have pred (p : ℝ) (lp : g.cutoff M s < p) (up : p ≤ g.D) :
      ∃ j ∈ A, bill j ≤ g.a*p := by
    obtain ⟨e,b⟩ := h.higher w ⟨(g.cut_price M s).1.trans lp.le,up⟩ lp
    obtain ⟨j,d,v,k⟩ := select_least e b
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,d,v⟩,?_⟩
    apply sup'_le
    intro x hx
    have y := k x (Nat.le_of_lt_succ (mem_range.mp hx))
    unfold plus at y
    unfold diff
    linarith
  obtain ⟨j,hj,_⟩ := pred _ short le_rfl
  obtain ⟨i,hi,best⟩ := A.exists_min_image bill ⟨j,hj⟩
  have tight : bill i ≤ g.a*g.cutoff M s := by
    by_contra! lt
    obtain ⟨p,l,d⟩ := exists_between (lt_min short ((lt_div_iff₀ g.apos).mpr
      (show g.cutoff M s * g.a < bill i by linarith)))
    obtain ⟨u,b⟩ := lt_min_iff.mp d
    obtain ⟨r,hr,less⟩ := pred p l u.le
    linarith [best r hr,(lt_div_iff₀ g.apos).mp b]
  obtain ⟨p,q⟩ := (mem_filter.mp hi).2
  refine ⟨i,p,q,?_⟩
  intro x hx
  have e : diff i x ≤ bill i := le_sup' (diff i) (show x ∈ I from
    mem_range.mpr (Nat.lt_succ_of_le hx))
  unfold diff at e
  unfold plus
  linarith

end Admission.Game
