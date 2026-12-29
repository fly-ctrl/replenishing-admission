import Admission.Cells
import Admission.Optimal

/-! A finite family of polynomial signs in the multiplier decides
    which rational function is the attained endpoint. -/
noncomputable section
namespace Admission.Game
open Param Polynomial
variable {s : Finset Test} {B : ℕ} {g h : Game}

structure Describes (B : ℕ) (s : Finset Test) : Prop where
  guard : Test.unitSpan ∈ s
  move : ∀ g h : Game, g.B = B → h.B = B →
      Test.Same s g.a g.D h.a h.D → g.Achievable → h.Achievable

theorem description (B : ℕ) : ∃ s : Finset Test, Describes B s := by
  classical
  obtain ⟨s,p⟩ := finite_tests B
  refine ⟨insert Test.unitSpan s,Finset.mem_insert_self _ _,?_⟩
  intro g h bg bh same
  exact p g h bg bh (fun i hi => same i (Finset.mem_insert_of_mem hi))

theorem Describes.touches (d : Describes B s) (bg : g.B = B) :
    ∃ k ∈ s, k.proper g.a ∧ g.endpoint = k.root g.a := by
  by_contra no
  obtain ⟨E,lt,fix⟩ := Test.raise no
  obtain ⟨u,b,a,e,w⟩ := g.endpoint_isGreatest.1
  let h : Game := {g with D := E, upper := (u.upper.trans e.le).trans lt.le}
  rw [←a,←e] at fix
  have win := d.move u h (b.trans bg) bg (by simpa only [h,a] using fix) w
  exact lt.not_ge (g.endpoint_isGreatest.2 ⟨h,rfl,rfl,rfl,win⟩)

theorem Describes.move_root (d : Describes B s) (bg : g.B = B) (bh : h.B = B)
    (m : Test.Match (Test.partition s) g.a h.a)
    (k : Test) (hk : k ∈ s) (p : k.proper g.a) (e : g.endpoint = k.root g.a) :
    k.root h.a ≤ h.endpoint := by
  obtain ⟨u,b,a,x,w⟩ := g.endpoint_isGreatest.1
  have y := m.transport hk p
  rw [←e] at y
  have t := y _ d.guard
  rw [Test.unit_iff,Test.unit_iff] at t
  let v : Game := {h with D := k.root h.a, upper := t.mp (u.upper.trans x.le)}
  have win := d.move u v (b.trans bg) bh (by simpa only [v,x,a] using y) w
  exact h.endpoint_isGreatest.2 ⟨v,rfl,rfl,rfl,win⟩

theorem Describes.agree (d : Describes B s) (bg : g.B = B) (bh : h.B = B)
    (m : Test.Match (Test.partition s) g.a h.a)
    (k : Test) (hk : k ∈ s) (p : k.proper g.a) (e : g.endpoint = k.root g.a) :
    k.proper h.a ∧ h.endpoint = k.root h.a := by
  refine ⟨m.valid hk p, le_antisymm ?_ (d.move_root bg bh m k hk p e)⟩
  obtain ⟨f,hf,q,v⟩ := d.touches bh
  rw [v]
  apply (m.order hf (m.symm.valid hf q) hk p).mp
  rw [←e]
  exact d.move_root bh bg m.symm f hf q v

/-- On each realized sign pattern of finitely many rational polynomials,
    one quotient works on that entire cell, even when a test vanishes. -/
theorem piecewise_rational (B : ℕ) :
    ∃ cells : Finset ℚ[X], ∀ g : Game, g.B = B →
      ∃ P Q : ℚ[X], ∀ h : Game, h.B = B →
        (∀ f ∈ cells, 0 ≤ aeval g.a f ↔ 0 ≤ aeval h.a f) →
        aeval h.a Q ≠ 0 ∧ h.endpoint = aeval h.a P / aeval h.a Q := by
  obtain ⟨s,d⟩ := description B
  refine ⟨Test.partition s,?_⟩
  intro g bg
  obtain ⟨k,hk,p,e⟩ := d.touches bg
  refine ⟨-k.base,k.slope,?_⟩
  intro h bh m
  rw [map_neg]
  exact d.agree bg bh m k hk p e

end Admission.Game
