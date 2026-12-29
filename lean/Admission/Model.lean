import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Online admission with departures

An offline plan annotates each offer with one bit. The online history contains
only public events, most recent first. A request at zero stock is declined.
All statements about revenue quantify over finite streams of arbitrary length.
-/
namespace Admission
structure Game where
  B : ℕ
  D : ℝ
  a : ℝ
  cap : 0 < B
  upper : 1 ≤ D
  ratio : 1 ≤ a

inductive Event where
  | fill
  | bid (p : ℝ)

inductive Step where
  | fill
  | bid (p : ℝ) (spend : Bool)

/-- No price, time, or prior action information is hidden from the online player
except future events and the comparator's choices. -/
abbrev Policy := List Event → ℝ → Bool

def after (f : Policy) (e : Event) : Policy := fun h p => f (h ++ [e]) p

abbrev Row := ℕ → ℝ
def plus (P : Row) (c : ℝ) : Row := fun x => P x + c
def flat (c : ℝ) : Row := fun _ => c
def line (z h : ℝ) : Row := fun x => z + (x:ℝ) * h

namespace Game
variable (g : Game)

theorem bpos : 0 < (g.B : ℝ) := by exact_mod_cast g.cap
theorem apos : 0 < g.a := by linarith [g.ratio]
theorem dpos : 0 < g.D := by linarith [g.upper]

def refill (n : ℕ) : ℕ := min g.B (n+1)
def Price (p : ℝ) : Prop := 1 ≤ p ∧ p ≤ g.D

def Valid (g : Game) : List Step → Prop
  | [] => True
  | .fill :: w => g.Valid w
  | .bid p _ :: w => g.Price p ∧ g.Valid w

def offline (g : Game) (x : ℕ) : List Step → ℝ
  | [] => 0
  | .fill :: w => g.offline (g.refill x) w
  | .bid p z :: w =>
    if z = true ∧ 0 < x then p + g.offline (x-1) w else g.offline x w

def online (g : Game) (n : ℕ) (f : Policy) : List Step → ℝ
  | [] => 0
  | .fill :: w => g.online (g.refill n) (after f .fill) w
  | .bid p _ :: w =>
    if f [] p = true ∧ 0 < n then p + g.online (n-1) (after f (.bid p)) w
    else g.online n (after f (.bid p)) w

def Competitive (f : Policy) : Prop :=
  ∀ w : List Step, g.Valid w → g.offline g.B w ≤ g.a * g.online g.B f w

def Achievable : Prop := ∃ f : Policy, g.Competitive f

def Bounds (n : ℕ) (P : Row) (f : Policy) : Prop :=
  ∀ x ≤ g.B, ∀ w : List Step, g.Valid w →
    g.offline x w ≤ P x + g.a * g.online n f w

theorem offline_mono {x y : ℕ} {w : List Step} (h : x ≤ y) (hw : g.Valid w) :
    g.offline x w ≤ g.offline y w := by
  induction w generalizing x y with
  | nil => simp [offline]
  | cons e w ih =>
    cases e with
    | fill =>
      exact ih (x := g.refill x) (y := g.refill y)
        (by unfold refill; omega) hw
    | bid p z =>
      change g.Price p ∧ _ at hw
      simp only [offline]
      split
      · rename_i c
        rw [if_pos (show z = true ∧ 0 < y from ⟨c.1, lt_of_lt_of_le c.2 h⟩)]
        exact add_le_add_right (ih (by omega) hw.2) _
      · rename_i hno
        split
        · rename_i c
          have hx : x = 0 := Nat.eq_zero_of_not_pos fun pos => hno ⟨c.1, pos⟩
          have e := ih (x := x) (y := y - 1) (by omega) hw.2
          linarith [hw.1.1]
        · exact ih h hw.2

theorem root_bounds {f : Policy} (hf : g.Competitive f) : g.Bounds g.B (flat 0) f := by
  intro x hx w hw
  simpa only [flat, zero_add] using (g.offline_mono hx hw).trans (hf w hw)
end Game
end Admission
