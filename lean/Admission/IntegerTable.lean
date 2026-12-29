import Admission.Machine

/-! A purely natural-number certificate format. Price and row entries
    have denominator L. The target factor is A/K. -/
namespace Admission

structure Entry (N : ℕ) where
  n : ℕ
  t : ℕ
  up : Fin N
  dn : Fin N
  P : List ℕ

structure Chart (N : ℕ) where
  start : Fin N
  tab : Fin N → Entry N

namespace Chart
variable {N : ℕ} (T : Chart N) (B L U A K : ℕ)

def amount (i : Fin N) (x : ℕ) := (T.tab i).P[x]?.getD 0

abbrev ValidAt (i : Fin N) : Prop :=
  let q := T.tab i
  q.n ≤ B ∧ L ≤ q.t ∧ q.t ≤ U ∧
  (T.tab q.up).n = min B (q.n+1) ∧
  (0 < q.n → (T.tab q.dn).n = q.n - 1) ∧
  ∀ j : Fin (B+1), let x := j.val
    T.amount q.up x ≤ T.amount i (x-1) ∧
    (x < B → T.amount i x ≤ T.amount i (x+1) ∧
      (L < q.t → T.amount i x + q.t ≤ T.amount i (x+1)) ∧
      (q.n = 0 → T.amount i x + U ≤ T.amount i (x+1))) ∧
    (0 < q.n → K*T.amount q.dn x ≤ K*T.amount i x + A*q.t ∧
      (x < B → K*(T.amount q.dn x+q.t) ≤ K*T.amount i (x+1) + A*q.t))

abbrev Valid : Prop :=
  (T.tab T.start).n = B ∧ (∀ j : Fin (B+1), T.amount T.start j.val = 0) ∧
  ∀ i, T.ValidAt B L U A K i

noncomputable def engine : Machine (Fin N) :=
  ⟨T.start,fun i => (T.tab i).n,fun i => ((T.tab i).t:ℝ)/L,
    fun i => (T.tab i).up, fun i => (T.tab i).dn⟩

noncomputable def value (i : Fin N) : Row := fun x => (T.amount i x:ℝ)/L

variable {T B L U A K}
theorem scaled {x y t : ℕ} (k : 0 < K) (l : 0 < L)
    (h : K*x ≤ K*y + A*t) :
    (x:ℝ)/L ≤ (y:ℝ)/L + ((A:ℝ)/K)*((t:ℝ)/L) := by
  have p : (0:ℝ) < K := by exact_mod_cast k
  have q : (0:ℝ) < L := by exact_mod_cast l
  have a : (K:ℝ)*x ≤ (K:ℝ)*y + (A:ℝ)*t := by exact_mod_cast h
  field_simp
  linarith

theorem sound (h : T.Valid B L U A K) (kl : 0 < K) (ll : 0 < L)
    (g : Game) (b : g.B = B) (d : g.D = (U:ℝ)/L) (a : g.a = (A:ℝ)/K) :
    g.ProofRows (T.engine L) (T.value L) := by
  have l : (0:ℝ) < L := by exact_mod_cast ll
  have v (i : Fin N) := h.2.2 i
  have c (i : Fin N) (x : ℕ) (hx : x ≤ g.B) :=
    (v i).2.2.2.2.2 ⟨x,by omega⟩
  dsimp only at c
  constructor
  · constructor
    · exact h.1.trans b.symm
    · intro i
      rw [b]
      exact (v i).1
    · intro i
      simp only [Game.Price,engine,d]
      constructor
      · rw [le_div_iff₀ l,one_mul]
        exact_mod_cast (v i).2.1
      · exact div_le_div_of_nonneg_right (by exact_mod_cast (v i).2.2.1) l.le
    · intro i
      simp only [Game.refill,engine,b]
      exact (v i).2.2.2.1
    · intro i
      exact (v i).2.2.2.2.1
  · intro x hx
    have e : T.amount T.start x = 0 := h.2.1 ⟨x,by omega⟩
    simp [engine,value,flat,e]
  · intro i x _
    exact div_nonneg (Nat.cast_nonneg _) l.le
  · intro i x hx
    have e := ((c i x hx.le).2.1 (by omega)).1
    exact div_le_div_of_nonneg_right (by exact_mod_cast e) l.le
  · intro i hi x hx
    simp only [engine, lt_div_iff₀ l, one_mul] at hi
    have e := ((c i x hx.le).2.1 (by omega)).2.1 (by exact_mod_cast hi)
    simp only [value,engine,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast e) l.le
  · intro i hi x hx
    have e := ((c i x hx.le).2.1 (by omega)).2.2 hi
    simp only [value,d,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast e) l.le
  · intro i x hx
    exact div_le_div_of_nonneg_right (by exact_mod_cast (c i x hx).1) l.le
  · intro i hi x hx
    obtain ⟨f,u⟩ := (c i x hx).2.2 hi
    have e := scaled kl ll f
    simp only [Game.pay,plus, Game.skip,value,engine,a]
    split
    · rename_i en
      rw [← min_add_add_right]
      apply le_min e
      have j := scaled kl ll (u (by omega))
      rw [Nat.cast_add,add_div] at j
      linarith
    · exact e

end Chart
end Admission
