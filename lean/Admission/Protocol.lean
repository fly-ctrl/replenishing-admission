import Admission.Equivalence

/-!
A specification check for the paper. The inputs below are a public word
and a separate finite bit string. The decision rule reads its public past
in chronological order. Neither its income nor its state update takes a
comparator bit as an argument.
-/
namespace Admission.Protocol

abbrev Rule := List Event → ℝ → Bool

def offers : List Event → ℕ
  | [] => 0
  | .fill :: w => offers w
  | .bid _ :: w => offers w + 1

def legal (g : Game) : List Event → Prop
  | [] => True
  | .fill :: w => legal g w
  | .bid p :: w => (1 ≤ p ∧ p ≤ g.D) ∧ legal g w

def income (g : Game) (f : Rule) (h : List Event) (n : ℕ) : List Event → ℝ
  | [] => 0
  | .fill :: w => income g f (h ++ [.fill]) (min g.B (n+1)) w
  | .bid p :: w =>
      let next := h ++ [.bid p]
      if f h p = true ∧ 0 < n then p + income g f next (n-1) w
      else income g f next n w

def revenue (g : Game) (x : ℕ) : List Event → List Bool → ℝ
  | [], _ => 0
  | .fill :: w, z => revenue g (min g.B (x+1)) w z
  | .bid p :: w, z =>
      if z.headD false = true ∧ 0 < x then p + revenue g (x-1) w z.tail
      else revenue g x w z.tail

def criterion (g : Game) : Prop :=
  ∃ f : Rule, ∀ w, legal g w → ∀ z : List Bool, z.length = offers w →
    revenue g g.B w z ≤ g.a * income g f [] g.B w

def merge : List Event → List Bool → List Step
  | [], _ => []
  | .fill :: w, z => .fill :: merge w z
  | .bid p :: w, z => .bid p (z.headD false) :: merge w z.tail

theorem split (s : List Step) : ∃ w z, (z : List Bool).length = offers w ∧ merge w z = s := by
  induction s with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons e s ih =>
    obtain ⟨w,z,h,rfl⟩ := ih
    cases e with
    | fill => exact ⟨.fill :: w,z,h,rfl⟩
    | bid p b => exact ⟨.bid p :: w,b :: z,congrArg Nat.succ h,rfl⟩

theorem valid (g : Game) (w : List Event) (z : List Bool) :
    g.Valid (merge w z) ↔ legal g w := by
  induction w generalizing z with
  | nil => exact Iff.rfl
  | cons e w ih =>
    cases e with
    | fill => exact ih z
    | bid p => exact and_congr_right fun _ => ih z.tail

theorem offline (g : Game) (x : ℕ) (w : List Event) (z : List Bool) :
    g.offline x (merge w z) = revenue g x w z := by
  induction w generalizing x z with
  | nil => rfl
  | cons e w ih =>
    cases e with
    | fill => exact ih _ _
    | bid p => simp only [merge, Game.offline, revenue, ih]

def resume (f : Rule) (h : List Event) : Policy := fun r => f (h ++ r.reverse)

theorem advance (f : Rule) (h : List Event) (e : Event) :
    after (resume f h) e = resume f (h ++ [e]) := by
  funext r p
  simp [resume, after]

theorem online (g : Game) (f : Rule) (h : List Event) (n : ℕ)
    (w : List Event) (z : List Bool) :
    g.online n (resume f h) (merge w z) = income g f h n w := by
  induction w generalizing h n z with
  | nil => rfl
  | cons e w ih =>
    cases e with
    | fill =>
      rw [merge, Game.online, advance, income]
      exact ih _ _ _
    | bid p =>
      have now : resume f h [] p = f h p := by simp [resume]
      simp only [merge, Game.online, advance, now, income, ih]

/-- Same quantifiers, with no offline bit in the decision rule's domain. -/
theorem paper_iff (g : Game) : criterion g ↔ g.Achievable := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨resume f [], ?_⟩
    intro s hs
    obtain ⟨w,z,len,rfl⟩ := split s
    rw [offline, online]
    exact h w ((valid g w z).mp hs) z len
  · rintro ⟨p,h⟩
    let f : Rule := fun past => p past.reverse
    have r : p = resume f [] := by funext u b; simp [f, resume]
    refine ⟨f,?_⟩
    intro w hw z _
    have a := h (merge w z) ((valid g w z).mpr hw)
    rwa [r,offline,online] at a

theorem paper_to_table (g : Game) : criterion g ↔ g.Certified :=
  (paper_iff g).trans g.finite_table_iff

theorem paper_to_machine (g : Game) : criterion g ↔ g.Implemented :=
  (paper_iff g).trans g.history_to_finite

end Admission.Protocol
