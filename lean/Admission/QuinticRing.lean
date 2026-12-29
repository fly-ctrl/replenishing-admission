import Admission.QuinticRoot

/-! Coefficient certificates for the quintic example. Multiply by the
    unknown factor by reducing the fifth power. Remaining signs follow
    from integer interval bounds. -/
namespace Admission.Game.Four
structure Vec where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ

namespace Vec
noncomputable def val (v : Vec) (x : ℝ) : ℝ :=
  ((v.c0:ℝ)+v.c1*x+v.c2*x^2+v.c3*x^3+v.c4*x^4)/232
def z : Vec := ⟨0,0,0,0,0⟩
def unit : Vec := ⟨232,0,0,0,0⟩
def six : Vec := ⟨1392,0,0,0,0⟩
def add (v w : Vec) : Vec :=
  ⟨v.c0+w.c0,v.c1+w.c1,v.c2+w.c2,v.c3+w.c3,v.c4+w.c4⟩
def sub (v w : Vec) : Vec :=
  ⟨v.c0-w.c0,v.c1-w.c1,v.c2-w.c2,v.c3-w.c3,v.c4-w.c4⟩
def shift (v : Vec) : Vec := ⟨1392*v.c4,v.c0+1056*v.c4,v.c1+52*v.c4,
  v.c2-65*v.c4,v.c3-13*v.c4⟩

def term (c : ℤ) (n : ℕ) := min (c*lowerNum^n) (c*upperNum^n) * denom^(4-n)
def floor (v : Vec) : ℤ :=
  v.c0*denom^4 + term v.c1 1 + term v.c2 2 + term v.c3 3 + term v.c4 4

abbrev Pass (v w : Vec) : Prop := 0 ≤ (w.sub v).floor
variable {x : ℝ}

theorem add_val (v w : Vec) (x : ℝ) : (v.add w).val x = v.val x + w.val x := by
  simp only [val,add,Int.cast_add]
  ring
theorem sub_val (v w : Vec) (x : ℝ) : (v.sub w).val x = v.val x - w.val x := by
  simp only [val,sub,Int.cast_sub]
  ring
theorem shift_val (v : Vec) (s : Solution x) : v.shift.val x = x*v.val x := by
  have e := congrArg (fun y => (v.c4:ℝ)*y) s.root
  simp only [poly,mul_zero] at e
  unfold val shift
  push_cast
  linarith

theorem denom_pos : (0:ℝ) < denom := by norm_num [denom]

theorem term_low (s : Solution x) (c : ℤ) (n : ℕ) (hn : n ≤ 4) :
    (term c n:ℝ) ≤ (c:ℝ)*x^n*denom^4 := by
  have l : (lowerNum:ℝ) ≤ x*denom := (div_le_iff₀ denom_pos).mp s.lower
  have u : x*(denom:ℝ) ≤ upperNum := (le_div_iff₀ denom_pos).mp s.upper
  have e : (0:ℝ) ≤ lowerNum := by norm_num [lowerNum]
  have a := pow_le_pow_left₀ e l n
  have b := pow_le_pow_left₀ (e.trans l) u n
  have t : min ((c:ℝ)*lowerNum^n) ((c:ℝ)*upperNum^n) ≤ (c:ℝ)*(x*denom)^n := by
    rcases le_total 0 (c:ℝ) with h | h
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left a h)
    · exact min_le_of_right_le (mul_le_mul_of_nonpos_left b h)
  rw [mul_pow,←mul_assoc] at t
  simp only [term,Int.cast_mul,Int.cast_min,Int.cast_pow]
  have m := mul_le_mul_of_nonneg_right t (pow_nonneg denom_pos.le (4-n))
  rwa [mul_assoc ((c:ℝ)*x^n),←pow_add,Nat.add_sub_of_le hn] at m

theorem floor_val (s : Solution x) (v : Vec) (h : 0 ≤ v.floor) :
    0 ≤ v.val x := by
  have e : (0:ℝ) ≤ v.floor := by exact_mod_cast h
  simp only [floor,Int.cast_add,Int.cast_mul,Int.cast_pow] at e
  have b1 := term_low s v.c1 1 (by decide)
  rw [pow_one] at b1
  apply le_of_mul_le_mul_right _ (pow_pos denom_pos 4)
  unfold val
  linarith [term_low s v.c2 2 (by decide),term_low s v.c3 3 (by decide),
    term_low s v.c4 4 (by decide)]

theorem trans {v w : Vec} (h : v.Pass w) (s : Solution x) : v.val x ≤ w.val x := by
  have e := floor_val s _ h
  rwa [sub_val,sub_nonneg] at e

@[simp] theorem z_val (x : ℝ) : z.val x = 0 := by norm_num [z,val]
@[simp] theorem unit_val (x : ℝ) : unit.val x = 1 := by norm_num [unit,val]
@[simp] theorem six_val (x : ℝ) : six.val x = 6 := by norm_num [six,val]

end Vec
end Admission.Game.Four
