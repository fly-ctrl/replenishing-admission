import Admission.QuinticRing
import Admission.Machine

namespace Admission.Game.Four
structure Line (N : ℕ) where
  n : ℕ
  t : Vec
  up : Fin N
  down : Fin N
  P : List Vec

structure Grid (N : ℕ) where
  start : Fin N
  entry : Fin N → Line N

namespace Grid
variable {N : ℕ} (T : Grid N)

def credit (i : Fin N) (x : ℕ) := (T.entry i).P[x]?.getD Vec.z
abbrev Check (i : Fin N) : Prop :=
  let q := T.entry i
  q.n ≤ 4 ∧ Vec.unit.Pass q.t ∧ q.t.Pass Vec.six ∧
  (T.entry q.up).n = min 4 (q.n+1) ∧
  (0 < q.n → (T.entry q.down).n = q.n-1) ∧
  ∀ j : Fin 5, let x := j.val
    Vec.z.Pass (T.credit i x) ∧
    (T.credit q.up x).Pass (T.credit i (x-1)) ∧
    (x < 4 → (T.credit i x).Pass (T.credit i (x+1)) ∧
      (q.t.Pass Vec.unit ∨ ((T.credit i x).add q.t).Pass (T.credit i (x+1))) ∧
      (q.n = 0 → ((T.credit i x).add Vec.six).Pass (T.credit i (x+1)))) ∧
    (0 < q.n → (T.credit q.down x).Pass ((T.credit i x).add q.t.shift) ∧
      (x < 4 → ((T.credit q.down x).add q.t).Pass ((T.credit i (x+1)).add q.t.shift)))

abbrev Valid : Prop :=
  (T.entry T.start).n = 4 ∧ (∀ j : Fin 5, (T.credit T.start j.val).Pass Vec.z) ∧
  ∀ i, T.Check i

noncomputable def machine (x : ℝ) : Machine (Fin N) :=
  ⟨T.start,fun i => (T.entry i).n,fun i => (T.entry i).t.val x,
    fun i => (T.entry i).up,fun i => (T.entry i).down⟩

noncomputable def value (x : ℝ) (i : Fin N) : Row := fun j => (T.credit i j).val x

variable {T}
theorem sound (test : T.Valid) {g : Game} (b : g.B = 4) (d : g.D = 6) (s : Solution g.a) :
    g.ProofRows (T.machine g.a) (T.value g.a) := by
  have st (i : Fin N) := test.2.2 i
  have c (i : Fin N) (x : ℕ) (hx : x ≤ g.B) := (st i).2.2.2.2.2 ⟨x,by omega⟩
  dsimp only at c
  constructor
  · constructor
    · exact test.1.trans b.symm
    · exact fun i => (st i).1.trans b.ge
    · intro i
      have l := Vec.trans (st i).2.1 s
      have u := Vec.trans (st i).2.2.1 s
      rw [Vec.unit_val] at l
      rw [Vec.six_val,←d] at u
      exact ⟨l,u⟩
    · intro i
      simp only [refill,b,machine]
      exact (st i).2.2.2.1
    · exact fun i => (st i).2.2.2.2.1
  · intro x hx
    have u := Vec.trans (test.2.1 ⟨x,by omega⟩) s
    rw [Vec.z_val] at u
    exact u
  · intro i x hx
    have u := Vec.trans (c i x hx).1 s
    rw [Vec.z_val] at u
    exact u
  · intro i x hx
    exact Vec.trans ((c i x hx.le).2.2.1 (by omega)).1 s
  · intro i hi x hx
    rcases ((c i x hx.le).2.2.1 (by omega)).2.1 with v | v
    · have t := Vec.trans v s
      rw [Vec.unit_val] at t
      exact False.elim (hi.not_ge t)
    have t := Vec.trans v s
    rw [Vec.add_val] at t
    exact t
  · intro i hi x hx
    have t := Vec.trans (((c i x hx.le).2.2.1 (by omega)).2.2 hi) s
    rw [Vec.add_val,Vec.six_val,←d] at t
    exact t
  · exact fun i x hx => Vec.trans (c i x hx).2.1 s
  · intro i hi x hx
    obtain ⟨f,e⟩ := (c i x hx).2.2.2 hi
    have t := Vec.trans f s
    rw [Vec.add_val,Vec.shift_val _ s] at t
    simp only [pay,plus,skip,machine,value]
    split
    · rw [← min_add_add_right]
      apply le_min t
      have a := Vec.trans (e (by omega)) s
      rw [Vec.add_val,Vec.add_val,Vec.shift_val _ s] at a
      linarith
    · exact t

end Grid
end Admission.Game.Four
