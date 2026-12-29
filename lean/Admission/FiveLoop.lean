import Admission.FiveNodes

/-! Each step of the turnover calculation has to be tight, even when the
    original device has arbitrary price-dependent transitions. -/
namespace Admission.Game.Five
variable {σ : Type} {M : Device σ} {s : σ} {j : ℕ} {z g l p : ℝ}

def Tail (M : Device σ) (s : σ) (j : ℕ) (z : ℝ) : Prop :=
  Node M s 1 ∧ ∀ x, j ≤ x → x ≤ 5 →
    amount M s x ≤ z + ((x:ℝ) - (j:ℝ))*1046900

def Needs (M : Device σ) (j : ℕ) (g : ℝ) : Prop :=
  ∀ s z, Tail M s j z → g ≤ z

def Has (M : Device σ) (n : ℕ) (v : ℝ) : Prop :=
  ∃ s, Node M s n ∧ fee M s = v

theorem final_credit (M : Device σ) : Needs M 5 2823080 := by
  intro s z t
  have h := t.1.last
  rw [contact.2] at h
  simpa only [sub_self,zero_mul,add_zero] using h.trans (t.2 5 le_rfl le_rfl)

variable [Fintype σ]

theorem pressure (w : five.Lawful M) (j : ℕ) (g l p : ℝ)
    (a : j ≤ 4) (lo : 70577 < l) (lp : 70577 < p)
    (bill : g+(5-(j:ℝ))*1046900+5*l = 5537580)
    (pay : g-(j:ℝ)*l = p)
    (later : Needs M (j+1) (g+5*p)) :
    Needs M j g ∧ (0 < j → ∀ s, Tail M s j g →
      Has M 1 l ∧ Has M 2 p ∧ ∃ i, Tail M i (j+1) (g+5*p)) := by
  have main (s : σ) (z : ℝ) (t : Tail M s j z) (limit : z ≤ g) :
      g ≤ z ∧ (0 < j → Has M 1 l ∧ Has M 2 p ∧ ∃ i, Tail M i (j+1) (g+5*p)) := by
    have top := t.2 5 (by omega) le_rfl
    norm_num at top
    have small : amount M s 5 < 5234500 := by linarith
    have f := t.1.bill w small
    norm_num only [Nat.reduceSub, contact.1] at f
    have high : l ≤ fee M s := by linarith
    have start := t.2 j le_rfl (by omega)
    have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have low : amount M s 0 ≤ p := by
      linarith [t.1.slope w (lo.trans_le high) j (by omega),mul_le_mul_of_nonneg_left high j0]
    obtain ⟨u,v,e⟩ := t.1.up w (by decide)
    have q := v.low w lp.le ((e 1 (by decide)).trans low)
    have y : amount M u 5 < 5234500 := by
      have b := t.2 4 a (by decide)
      norm_num at b
      have i := e 5 le_rfl
      norm_num at i
      linarith
    obtain ⟨i,r,k⟩ := v.buy w y
    have next : Tail M i (j+1) (z+5*fee M u) := by
      refine ⟨r,?_⟩
      intro x jx bx
      have g' := t.2 (x-1) (by omega) (by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ x),Nat.cast_one] at g'
      push_cast
      linarith [k x bx,e x bx]
    have req := later _ _ next
    refine ⟨by linarith,?_⟩
    intro jp
    have eq : fee M u = p := by linarith
    have hit := v.slope w (lp.trans_eq eq.symm) 1 (by decide)
    norm_num at hit
    have strict : 0 < (j:ℝ) := by exact_mod_cast jp
    have b : fee M s ≤ l := by
      apply le_of_mul_le_mul_left _ strict
      linarith [v.nn 0 (by decide),e 1 (by decide),t.1.slope w (lo.trans_le high) j (by omega)]
    rw [show z=g by linarith,eq] at next
    exact ⟨⟨s,t.1,le_antisymm b high⟩,⟨u,v,eq⟩,i,next⟩
  constructor
  · intro s z t
    exact (le_total g z).elim id (fun h => (main _ _ t h).1)
  · exact fun jp s t => (main _ _ t le_rfl).2 jp

theorem turnover (w : five.Lawful M) (e : Node M s 0) (b : amount M s 5 ≤ 5537580) :
    Has M 1 209380 ∧ Has M 2 93700 ∧ Has M 1 325060 ∧ Has M 2 121460 ∧
    Has M 1 412980 ∧ Has M 2 139940 ∧ Has M 1 482420 ∧ Has M 2 148900 := by
  obtain ⟨u,r,fill⟩ := e.up w (by decide)
  have h : Tail M u 1 303080 := by
    refine ⟨r,?_⟩
    intro x hx bx
    have q := e.tail w (by rw [e.empty]; norm_num) (x-1) (by omega)
    rw [Nat.cast_sub hx,e.empty,Nat.cast_one] at q
    norm_num
    linarith [fill x bx]
  have d := pressure w 4 2078580 482420 148900 (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact final_credit M)
  have c := pressure w 3 1378880 412980 139940 (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact d.1)
  have b' := pressure w 2 771580 325060 121460 (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact c.1)
  have a := pressure w 1 303080 209380 93700 (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact b'.1)
  obtain ⟨p1,q1,i,x⟩ := a.2 one_pos u h
  norm_num at x
  obtain ⟨p2,q2,k,y⟩ := b'.2 (by decide) i x
  norm_num at y
  obtain ⟨p3,q3,l,z⟩ := c.2 (by decide) k y
  norm_num at z
  obtain ⟨p4,q4,_⟩ := d.2 (by decide) l z
  exact ⟨p1,q1,p2,q2,p3,q3,p4,q4⟩

end Admission.Game.Five
