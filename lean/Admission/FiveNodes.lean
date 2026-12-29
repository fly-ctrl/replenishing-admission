import Admission.Compact
import Admission.FiveExact

/-! Entries and prices are measured in units of 1/70577. The states
    below are selected in the original finite carrier. -/
noncomputable section
namespace Admission.Game.Five
variable {σ : Type} {M : Device σ} {s : σ} {n : ℕ}

def amount (M : Device σ) (s : σ) (x : ℕ) := 70577 * five.future M s x
def fee (M : Device σ) (s : σ) := 70577 * five.cutoff M s
structure Node (M : Device σ) (s : σ) (n : ℕ) : Prop where
  least : five.Least M s
  stock : M.stock s = n

theorem full [Fintype σ] (w : five.Lawful M) (v : five.Competitive (M.policy M.start)) :
    ∃ s, Node M s 5 ∧ amount M s 5 ≤ 0 := by
  obtain ⟨i,hi,m,t⟩ := w.begin v
  have e : five.future M i 5 ≤ 0 := t 5 le_rfl
  exact ⟨i,⟨m,hi⟩,by unfold amount; linarith⟩

theorem contact : 70577*five.cost 0 = 5537580 ∧ 70577*five.cost 1 = 2823080 :=
  ((show five.Achievable from ⟨_,five_witness⟩).root.five_contacts rfl rfl le_rfl).2

theorem Node.last (v : Node M s n) : 70577*five.cost n ≤ amount M s 5 := by
  have z := v.least.last
  rw [v.stock] at z
  exact mul_le_mul_of_nonneg_left z (by norm_num)

theorem Node.empty (v : Node M s 0) : fee M s = 1046900 := by
  rw [fee,cut_empty five M v.stock]
  norm_num [five,fiveSpan]

theorem bottom (M : Device σ) (s : σ) : 70577 ≤ fee M s := by
  unfold fee
  linarith [(five.cut_price M s).1]

theorem Node.nn (v : Node M s n) (x : ℕ) (hx : x ≤ 5) : 0 ≤ amount M s x :=
  mul_nonneg (by norm_num) (v.least.bounds.nn x hx)

theorem Node.slope (v : Node M s n) (w : five.Lawful M) (p : 70577 < fee M s)
    (x : ℕ) (hx : x ≤ 5) :
    amount M s 0 + (x:ℝ)*fee M s ≤ amount M s x := by
  have i : 1 < five.cutoff M s := by unfold fee at p; linarith
  have e := (v.least.slope w i).segment hx
  unfold amount fee
  linarith

theorem Node.tail (v : Node M s n) (w : five.Lawful M) (p : 70577 < fee M s)
    (x : ℕ) (hx : x ≤ 5) :
    amount M s x ≤ amount M s 5 - (5-(x:ℝ))*fee M s := by
  have i : 1 < five.cutoff M s := by unfold fee at p; linarith
  have e := (v.least.slope w i).bound hx
  change five.future M s x ≤ five.future M s 5 - ((5:ℕ)-(x:ℝ))*five.cutoff M s at e
  norm_num at e
  unfold amount fee
  linarith

theorem Node.low (v : Node M s n) (w : five.Lawful M)
    {u : ℝ} (l : 70577 ≤ u) (e : amount M s 1 ≤ u) : fee M s ≤ u := by
  by_contra! lt
  have y := v.slope w (l.trans_lt lt) 1 (by decide)
  norm_num at y
  linarith [v.nn 0 (by decide)]

theorem Node.cap (v : Node M s n) (w : five.Lawful M)
    {u : ℝ} (l : 70577 ≤ u) (e : amount M s 5 ≤ 5*u) : fee M s ≤ u := by
  by_contra! lt
  have y := v.slope w (l.trans_lt lt) 5 le_rfl
  norm_num at y
  linarith [v.nn 0 (by decide)]

variable [Fintype σ]

theorem Node.up (v : Node M s n) (w : five.Lawful M) (p : n < 5) :
    ∃ j, Node M j (n+1) ∧ ∀ x ≤ 5, amount M j x ≤ amount M s (x-1) := by
  obtain ⟨j,stock,m,z⟩ := v.least.up w
  rw [v.stock,refill,min_eq_right p] at stock
  exact ⟨j,⟨m,stock⟩,fun x hx => mul_le_mul_of_nonneg_left (z x hx) (by norm_num)⟩

theorem Node.buy (v : Node M s n) (w : five.Lawful M) (small : amount M s 5 < 5234500) :
    ∃ j, Node M j (n-1) ∧ ∀ x ≤ 5, amount M j x ≤ amount M s x + 5*fee M s := by
  have e : five.future M s five.B < five.B*five.D := by
    change five.future M s 5 < ((5:ℕ):ℝ)*(1046900/70577)
    unfold amount at small
    norm_num
    linarith
  have k := v.least.short w (by norm_num [five,fiveSpan]) e
  obtain ⟨j,stock,m,z⟩ := v.least.down w k
  rw [v.stock] at stock
  refine ⟨j,⟨m,stock⟩,?_⟩
  intro x hx
  have q : five.future M j x ≤ five.future M s x + 5*five.cutoff M s := z x hx
  unfold amount fee
  linarith

theorem Node.bill (v : Node M s n) (w : five.Lawful M) (small : amount M s 5 < 5234500) :
    70577*five.cost (n-1) ≤ amount M s 5 + 5*fee M s := by
  obtain ⟨_,m,z⟩ := v.buy w small
  exact m.last.trans (z _ le_rfl)

end Admission.Game.Five
