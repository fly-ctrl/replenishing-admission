import Admission.QuinticBound
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Admission.Game.Four

def lowerNum : ℤ := 361065288347
def upperNum : ℤ := 361065288348
def denom : ℤ := 100000000000
def lo : ℝ := (lowerNum:ℝ)/denom
def hi : ℝ := (upperNum:ℝ)/denom

structure Solution (x : ℝ) : Prop where
  lower : lo ≤ x
  upper : x ≤ hi
  root : poly x = 0

theorem exists_solution : ∃ x, Solution x := by
  have c : Continuous poly := by unfold poly; fun_prop
  have b : lo ≤ hi := by norm_num [lo,hi,lowerNum,upperNum,denom]
  have e : (0:ℝ) ∈ Set.Icc (poly lo) (poly hi) := by
    norm_num [Set.mem_Icc, poly,lo,hi,lowerNum,upperNum,denom]
  obtain ⟨x,r,y⟩ := intermediate_value_Icc b c.continuousOn e
  exact ⟨x,r.1,r.2,y⟩

theorem expand (x : ℝ) :
    poly x = (x-3)^5+28*(x-3)^4+311*(x-3)^3+1505*(x-3)^2+2196*(x-3)-1977 := by
  unfold poly
  ring

theorem increasing {x y : ℝ} (l : 3 ≤ x) (e : x < y) : poly x < poly y := by
  have p (k : ℕ) := pow_le_pow_left₀ (sub_nonneg.mpr l) (sub_le_sub e.le le_rfl) k
  rw [expand,expand]
  linarith [p 2,p 3,p 4,p 5]

variable {x : ℝ}
theorem Solution.bands (s : Solution x) : 361/100 < x ∧ x < 3611/1000 :=
  ⟨lt_of_lt_of_le (by norm_num [lo,lowerNum,denom]) s.lower,
   lt_of_le_of_lt s.upper (by norm_num [hi,upperNum,denom])⟩

theorem Solution.unique (s : Solution x) {y : ℝ} (l : 3 ≤ y) (r : poly y = 0) : y = x := by
  rcases lt_trichotomy y x with h | h | h
  · linarith [increasing l h,s.root]
  · exact h
  · linarith [increasing (by linarith [s.bands.1]) h,s.root]

theorem Solution.necessary (s : Solution x) {g : Game} (b : g.B = 4) (d : g.D = 6)
    (h : g.Achievable) : x ≤ g.a := by
  by_contra! e
  let y := max (361/100) g.a
  have small : y < x := max_lt s.bands.1 e
  have v : g.a ≤ y := le_max_right _ _
  have l : 361/100 ≤ y := le_max_left _ _
  let u : Game := {g with a := y, ratio := g.ratio.trans v}
  have w : u.Achievable :=
    h.stretch (h := u) rfl v (mul_le_mul_of_nonneg_left v g.dpos.le)
  have m : 0 ≤ poly y := Four.lower (g := u) w.root b d l (small.trans s.bands.2).le
  exact (increasing (by linarith only [l] : 3 ≤ y) small).not_ge (s.root.le.trans m)

end Admission.Game.Four
