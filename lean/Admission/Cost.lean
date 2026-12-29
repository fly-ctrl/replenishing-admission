import Admission.Threshold

/-! Minimal common last-column cost and the slope that it forces. -/
namespace Admission.Game
variable (g : Game)

def costs (n : ℕ) : Set ℝ := {z | g.Live n (flat z)}
noncomputable def cost (n : ℕ) : ℝ := sInf (g.costs n)
noncomputable def mark (n : ℕ) : ℝ :=
  if n = 0 then g.D else max 1 ((g.cost (n-1) - g.cost n)/g.a)

def Upper (P : Row) (h : ℝ) : Prop := ∀ i < g.B, P (i+1) ≤ P i + h
def roof (s h : ℝ) : Row := fun x => s - ((g.B:ℝ) - (x:ℝ))*h
noncomputable def anchor (n : ℕ) : Row :=
  fun x => max 0 (g.roof (g.cost n) (g.mark n) x)

variable {g} {P Q : Row} {n x : ℕ} {t h : ℝ}

theorem Root.exists_cost (w : g.Root) (hn : n ≤ g.B) : (g.costs n).Nonempty := by
  induction hn using Nat.decreasingInduction with
  | self => exact ⟨0,w⟩
  | of_succ n h ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨z+g.a*g.D, Live.lose (n := n) hz⟩

theorem costs_bdd (g : Game) (n : ℕ) : BddBelow (g.costs n) :=
  ⟨0, fun _ e => Live.nn e 0 (Nat.zero_le _)⟩

theorem Live.last (w : g.Live n P) (r : g.Rise P) : g.cost n ≤ P g.B := by
  exact csInf_le (g.costs_bdd n) (show P g.B ∈ g.costs n from
    w.mono (Q := flat (P g.B)) (fun _ h => r.le h le_rfl))

theorem Root.attain (w : g.Root) (hn : n ≤ g.B) : g.Live n (flat (g.cost n)) := by
  refine Live.closed ?_
  intro e he
  obtain ⟨z, hz, hb⟩ := exists_lt_of_csInf_lt (w.exists_cost hn)
    (show g.cost n < g.cost n + e from lt_add_of_pos_right _ he)
  exact Live.mono hz (fun _ _ => hb.le)

theorem Root.cost_nn (w : g.Root) (hn : n ≤ g.B) : 0 ≤ g.cost n :=
  (w.attain hn).nn _ (Nat.zero_le _)

theorem Root.cost_full (w : g.Root) : g.cost g.B = 0 :=
  le_antisymm (csInf_le (g.costs_bdd _) w) (w.cost_nn le_rfl)

theorem Root.mark_price (w : g.Root) (hn : n ≤ g.B) : g.Price (g.mark n) := by
  cases n with
  | zero => exact ⟨g.upper,le_rfl⟩
  | succ n =>
    have u := ((w.attain hn).lose).last (fun _ _ => le_rfl)
    simp only [flat,plus] at u
    have b : (g.cost n - g.cost (n+1)) / g.a ≤ g.D :=
      (div_le_iff₀ g.apos).mpr (by linarith)
    simp only [mark, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, Price]
    exact ⟨le_max_left _ _, max_le g.upper b⟩

theorem cost_step (g : Game) (hn : 0 < n) :
    g.cost (n-1) ≤ g.cost n + g.a * g.mark n := by
  have e : (g.cost (n-1)-g.cost n)/g.a ≤ g.mark n := by
    rw [mark, if_neg hn.ne']
    exact le_max_right _ _
  linarith [(div_le_iff₀ g.apos).mp e]

theorem Normal.cost_buy (w : g.Normal n P t Q) (hn : 0 < n) :
    g.cost (n-1) ≤ P g.B + g.a * t := by
  have e := (w.accepted hn).last (w.rise.skip.plus _)
  simpa only [pay, skip, plus, if_neg (lt_irrefl _), w.last] using e

theorem Normal.lower (w : g.Normal n (flat (g.cost n)) t Q) : g.mark n ≤ t := by
  by_cases hn : 0 < n
  · rw [mark, if_neg hn.ne']
    have e := w.cost_buy hn
    simp only [flat] at e
    exact max_le w.price.1 ((div_le_iff₀ g.apos).mpr (by linarith))
  have z : n = 0 := by omega
  rw [w.empty z, mark, if_pos z]

theorem Upper.bound (c : g.Upper P h) (hx : x ≤ g.B) :
    g.roof (P g.B) h x ≤ P x := by
  suffices b : ∀ i, x ≤ i → i ≤ g.B → P i ≤ P x + ((i:ℝ)-x)*h by
    unfold roof
    linarith [b g.B hx le_rfl]
  intro i hxi
  induction hxi with
  | refl => intro; simp
  | @step i hi ih =>
    intro b
    have e := ih (by omega)
    push_cast
    linarith [c i (by omega)]

theorem Slope.bound (c : g.Slope P h) (hx : x ≤ g.B) :
    P x ≤ g.roof (P g.B) h x := by
  suffices b : ∀ i, x ≤ i → i ≤ g.B → P x + ((i:ℝ)-x)*h ≤ P i by
    unfold roof
    linarith [b g.B hx le_rfl]
  intro i hxi
  induction hxi with
  | refl => intro; simp
  | @step i hi ih =>
    intro b
    have e := ih (by omega)
    push_cast
    linarith [c i (by omega)]

theorem Normal.forced (w : g.Normal n (flat (g.cost n)) t Q)
    (h : 1 < g.mark n ∨ n = 0) : g.Slope Q (g.mark n) := by
  rcases h with h | h
  · intro i hi
    exact le_trans (add_le_add_right w.lower _) (w.floor (h.trans_le w.lower) _ hi)
  · rw [mark,if_pos h]
    exact w.closed h

theorem Root.high_anchor (w : g.Root) (hn : n ≤ g.B) (h : 1 < g.mark n ∨ n = 0) :
    g.Live n (g.anchor n) := by
  obtain ⟨t,Q,u⟩ := (w.attain hn).normalize (fun _ _ => le_rfl)
  apply u.live.mono
  intro x hx
  have b := (u.forced h).bound hx
  rw [u.last] at b
  exact b.trans (le_max_right _ _)

theorem Live.dominates (w : g.Live n P) (r : g.Rise P) (c : g.Upper P (g.mark n)) :
    g.Below (g.anchor n) P := by
  intro x hx
  exact max_le (w.nn _ hx) (le_trans (sub_le_sub (w.last r) le_rfl) (c.bound hx))

end Admission.Game
