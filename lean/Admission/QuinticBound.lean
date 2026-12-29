import Admission.Turnover
import Admission.Transfer

/-! Independently replay the lower bound for a non-rational endpoint
    discovered by the synthesis program. -/
noncomputable section
namespace Admission.Game.Four

def poly (x : ℝ) := x^5+13*x^4+65*x^3-52*x^2-1056*x-1392
def budget (x : ℝ) := 2*x+x^2/2
def extra (x : ℝ) := budget x*(1+x/4)-24
def p (x : ℝ) := extra x+x+2-4*(6/x)
def q (x : ℝ) := extra x+(x+3)*(1+p x)-9*(6/x)

theorem identity {x : ℝ} (h : 0 < x) :
    poly x = 8*(x*(budget x/4)+x*(1+p x+q x)-24) := by
  unfold poly q p extra budget
  field_simp
  ring

theorem band {x : ℝ} (lo : 361/100 ≤ x) (hi : x ≤ 3611/1000) :
    21328/10000 ≤ extra x ∧ extra x ≤ 2147/1000 ∧
    1661/1000 ≤ 6/x ∧ 6/x ≤ 16621/10000 ∧ 1094/1000 ≤ p x ∧ p x ≤ 1115/1000 ∧
    1 ≤ q x := by
  have hx : 0 < x := by linarith
  have a : 1373605/100000 ≤ budget x := by unfold budget; nlinarith
  have b : budget x ≤ 13741661/1000000 := by unfold budget; nlinarith
  have c : 21328/10000 ≤ extra x := by unfold extra; nlinarith
  have d : extra x ≤ 2147/1000 := by unfold extra; nlinarith
  have e : 1661/1000 ≤ 6/x := (le_div_iff₀ hx).mpr (by linarith)
  have f : 6/x ≤ 16621/10000 := (div_le_iff₀ hx).mpr (by linarith)
  have i : 1094/1000 ≤ p x := by unfold p; linarith
  have j : p x ≤ 1115/1000 := by unfold p; linarith
  exact ⟨c,d,e,f,i,j,by unfold q; nlinarith⟩

variable {g : Game}
theorem init (w : g.Root) (b : g.B = 4) (lo : 361/100 ≤ g.a) (hi : g.a ≤ 3611/1000) :
    g.cost 0 ≤ extra g.a+24 ∧
    g.cost 0-g.cost 1 ≤ g.a*(budget g.a/4) := by
  have j : g.cost 4 ≤ 0 := by simpa only [b] using w.cost_full.le
  have u := w.advance (by decide) (by omega) j (p := 1) le_rfl (by norm_num [b])
  have v : g.cost 3 ≤ g.a := by simpa using u
  have h := w.advance (by decide) (by omega) v (p := 1) le_rfl (by norm_num [b]; linarith)
  have k : g.cost 2 ≤ 2*g.a := by norm_num at h; linarith
  have e := w.advance (by decide) (by omega) k (p := g.a/2) (by linarith)
    (by norm_num [b]; linarith)
  norm_num at e
  have f : g.cost 1 ≤ budget g.a := by unfold budget; linarith
  have m := w.advance (n := 1) one_pos (by omega) le_rfl (p := budget g.a/4)
    (by unfold budget; nlinarith) (by norm_num [b]; linarith)
  norm_num at m
  exact ⟨by unfold extra; linarith,by linarith⟩

theorem lower (w : g.Root) (b : g.B = 4) (d : g.D = 6)
    (lo : 361/100 ≤ g.a) (hi : g.a ≤ 3611/1000) : 0 ≤ poly g.a := by
  obtain ⟨_,z,l,u,h,r,t⟩ := band lo hi
  obtain ⟨cash,step⟩ := init w b lo hi
  have c : 2 ≤ g.B := by omega
  have unit := mul_div_cancel₀ (6:ℝ) g.apos.ne'
  have r1 := w.start_region.push g.cap c (6/g.a) 1 (by linarith)
    (by norm_num [d]; linarith) le_rfl (by norm_num [b,d]; linarith)
  have r2 := r1.push c c (2*(6/g.a)-1) (p g.a) (by linarith)
    (by norm_num [d]; linarith) (by linarith) (by norm_num [b,d]; unfold p; linarith)
  have r3 := r2.push (by omega) c (3*(6/g.a)-1-p g.a) (q g.a) (by linarith)
    (by norm_num [d]; linarith) t (by norm_num [b,d]; unfold q; linarith)
  have endgame := r3.last (by omega)
  norm_num [d] at endgame
  rw [identity g.apos]
  linarith

end Admission.Game.Four
