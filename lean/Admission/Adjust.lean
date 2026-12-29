import Admission.Equivalence
import Admission.Atoms

/-! The actual physical table can be deformed by preserving finitely
    many comparisons. This includes the special price-one branch. -/
namespace Admission.Game
open Param Filter Topology

variable {σ : Type} {g h : Game} {M : Machine σ} {P Q : σ → Row} {U : σ → ℝ}

theorem ProofRows.adjust (c : g.ProofRows M P) (b : h.B = g.B)
    (e : Atom.Ordered g.B g.D g.a M.price P h.D h.a U Q) :
    h.ProofRows {M with price := U} Q := by
  have bound := c.physical
  constructor
  · constructor
    · exact bound.start.trans b.symm
    · exact fun s => (bound.cap s).trans b.ge
    · exact fun s => ⟨e .unit (.price s) (bound.legal s).1,
        e (.price s) .span (bound.legal s).2⟩
    · intro s
      simpa only [refill,b] using bound.fill s
    · exact bound.buy
  · intro x hx
    exact e (.column M.start ⟨x,by omega⟩) .nil (c.zero x (by omega))
  · intro s x hx
    exact e .nil (.column s ⟨x,by omega⟩) (c.nn s x (by omega))
  · intro s x hx
    exact e (.column s ⟨x,by omega⟩) (.column s ⟨x+1,by omega⟩) (c.rise s x (by omega))
  · intro s high x hx
    have prev : 1 < M.price s := lt_of_not_ge
      (fun v => high.not_ge (e (.price s) .unit v))
    exact e (.plusPrice s ⟨x,by omega⟩ s) (.column s ⟨x+1,by omega⟩)
      (c.refuse s prev x (by omega))
  · intro s empty x hx
    exact e (.plusSpan s ⟨x,by omega⟩) (.column s ⟨x+1,by omega⟩)
      (c.empty s empty x (by omega))
  · intro s x hx
    exact e (.column (M.up s) ⟨x,by omega⟩) (.column s ⟨x-1,by omega⟩)
      (c.fill s x (by omega))
  · intro s stock x hx
    have v := c.buy s stock x (hx.trans b.le)
    have o : P (M.down s) x ≤ P s x + g.a*M.price s :=
      v.trans (add_le_add_left (g.skip_le _ _ _ (hx.trans b.le)) _)
    have w : Q (M.down s) x ≤ Q s x + h.a*U s :=
      e (.column (M.down s) ⟨x,by omega⟩) (.paid s ⟨x,by omega⟩) o
    simp only [pay,plus,skip,b]
    split
    · rename_i lt
      rw [← min_add_add_right]
      refine le_min w ?_
      simp only [pay,plus,skip,if_pos lt] at v
      have d : P (M.down s) x + M.price s ≤ P s (x+1) + g.a*M.price s := by
        linarith [min_le_right (P s x) (P s (x+1) - M.price s)]
      have z : Q (M.down s) x + U s ≤ Q s (x+1) + h.a*U s :=
        e (.plusPrice (M.down s) ⟨x,by omega⟩ s) (.paid s ⟨x+1,by omega⟩) d
      linarith
    · exact w

theorem Achievable.nearby {u : ℝ} {r : Regular u} {D a : Curve}
    (w : g.Achievable) (rd : r.rhs D) (ra : r.coef a) (d : D u = g.D) (k : a u = g.a) :
    ∀ᶠ t in 𝓝 u, ∀ h : Game, h.B = g.B → h.D = D t → h.a = a t → h.Achievable := by
  classical
  obtain ⟨S,_,c⟩ := w.certified
  obtain ⟨M,z⟩ := c.machine
  filter_upwards [Atom.nearby g.B rd ra M.price (fun x => x.val.row)] with t v
  intro h b hd ha
  obtain ⟨U,Q,y⟩ := v
  rw [d,k,←hd,←ha] at y
  exact ⟨_,(z.adjust b y).correct⟩

end Admission.Game
