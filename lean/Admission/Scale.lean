import Admission.Contraction
import Mathlib.Algebra.Order.Ring.Pow

/-! A uniform price span bound. No transcendental arithmetic is needed. -/
namespace Admission.Game
variable {g : Game} {n k : ℕ}

noncomputable def scale (g : Game) : ℝ := ((g.B:ℝ) + g.a)/(g.B+1)
theorem scale_one (g : Game) : 1 ≤ g.scale := by
  unfold scale
  exact (le_div_iff₀ (by positivity : (0:ℝ) < g.B+1)).mpr (by linarith [g.ratio])
theorem scale_pos (g : Game) : 0 < g.scale := by linarith [g.scale_one]

theorem Root.cost_floor (w : g.Root) : (g.B:ℝ) * g.D ≤ g.cost 0 := by
  obtain ⟨_,Q,e⟩ := (w.attain (Nat.zero_le _)).normalize (fun _ _ => le_rfl)
  have b := (e.closed rfl).bound (Nat.zero_le _)
  rw [e.last] at b
  have u := e.live.nn _ (Nat.zero_le _)
  simp only [roof, flat, Nat.cast_zero] at b
  linarith

theorem Root.advance (w : g.Root) (hn : 0 < n) (hb : n ≤ g.B) {z p : ℝ}
    (e : g.cost n ≤ z) (l : 1 ≤ p) (u : z ≤ (g.B:ℝ) * p) :
    g.cost (n-1) ≤ z + g.a * p := by
  by_cases b : g.mark n ≤ 1
  · nlinarith [g.cost_step hn, g.apos]
  obtain ⟨t,Q,v⟩ := (w.attain hb).normalize (fun _ _ => le_rfl)
  have f := (v.forced (.inl (lt_of_not_ge b))).bound (Nat.zero_le _)
  rw [v.last] at f
  simp only [roof, flat, Nat.cast_zero] at f
  have d := v.live.nn _ (Nat.zero_le _)
  have q : g.mark n ≤ p := le_of_mul_le_mul_left (by linarith) g.bpos
  nlinarith [g.cost_step hn,g.apos]

theorem Root.stage (w : g.Root) (i : ℕ) (hi : i ≤ g.B) :
    g.cost (g.B-i) ≤ (i:ℝ)*g.a ∨
      ∃ j : ℕ, j ≤ i ∧ (g.B:ℝ) ≤ (j:ℝ)*g.a ∧
        g.cost (g.B-i) ≤ (j:ℝ)*g.a*(1+g.a/g.B)^(i-j) := by
  let z := 1+g.a/g.B
  have one : 1 ≤ z := le_add_of_nonneg_right (div_nonneg g.apos.le g.bpos.le)
  have step {n : ℕ} (hn : 0 < n) (hb : n ≤ g.B) {s : ℝ}
      (e : g.cost n ≤ s) (u : (g.B:ℝ) ≤ s) : g.cost (n-1) ≤ s*z := by
    have b := w.advance hn hb e ((le_div_iff₀ g.bpos).mpr (by simpa only [one_mul] using u))
      (by rw [mul_div_cancel₀ _ g.bpos.ne'])
    simpa only [show s*z = s+g.a*(s/g.B) by dsimp [z]; ring] using b
  induction i with
  | zero =>
    left
    simp [w.cost_full]
  | succ i ih =>
    rw [show g.B-(i+1) = g.B-i-1 by omega]
    obtain c | ⟨j,ji,d,e⟩ := ih (by omega)
    · rcases le_total ((i:ℝ)*g.a) g.B with q | q
      · left
        have d := w.advance (by omega) (by omega) c (p := 1) le_rfl (by simpa using q)
        push_cast
        linarith
      · exact .inr ⟨i,by omega,q,by simpa using step (by omega) (by omega) c q⟩
    · refine .inr ⟨j,by omega,d,?_⟩
      have h : (g.B:ℝ) ≤ (j:ℝ)*g.a*z^(i-j) := by
        exact d.trans (le_mul_of_one_le_right (g.bpos.le.trans d) (one_le_pow₀ one))
      rw [show i+1-j=i-j+1 by omega, pow_succ, ← mul_assoc]
      exact step (by omega) (by omega) e h

theorem Root.no_refill (w : g.Root) : ∃ k : ℕ, 0 < k ∧ k ≤ g.B ∧
    g.D ≤ k*(g.a/g.B)*(1+g.a/g.B)^(g.B-k) := by
  have v := w.stage g.B le_rfl
  rw [Nat.sub_self] at v
  rcases v with h | ⟨k,b,r,h⟩
  · refine ⟨g.B,g.cap,le_rfl,?_⟩
    rw [Nat.sub_self, pow_zero, mul_one, mul_div_cancel₀ _ g.bpos.ne']
    exact le_of_mul_le_mul_left (w.cost_floor.trans h) g.bpos
  · have p : 0 < k := by
      by_contra! e
      rw [show k=0 by omega, Nat.cast_zero,zero_mul] at r
      exact g.bpos.not_ge r
    refine ⟨k,p,b,?_⟩
    apply le_of_mul_le_mul_left _ g.bpos
    rw [← mul_assoc, mul_left_comm (g.B:ℝ) (k:ℝ), mul_div_cancel₀ _ g.bpos.ne']
    exact w.cost_floor.trans h

/-- Supporting-line inequality at x = 1/k. -/
theorem power_support (hk : 0 < k) {x : ℝ} (hx : 0 < x) :
    (k:ℝ)*x * (1+1/(k:ℝ))^(k+1) ≤ (1+x)^(k+1) := by
  have p : 0 < (k:ℝ) := by exact_mod_cast hk
  have q : 0 < 1+1/(k:ℝ) := by positivity
  have e := one_add_mul_sub_le_pow
    (show (-1:ℝ) ≤ (1+x)/(1+1/k) by
      exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (by positivity)) (k+1)
  push_cast at e
  rw [show 1 + ((k:ℝ)+1)*((1+x)/(1+1/k)-1) = (k:ℝ)*x by field_simp; ring,
      div_pow] at e
  exact (le_div_iff₀ (by positivity)).mp e

theorem power_anti (hk : 0 < k) (b : k ≤ n) :
    (1+1/(n:ℝ))^(n+1) ≤ (1+1/(k:ℝ))^(k+1) := by
  induction b with
  | refl => exact le_rfl
  | @step i hi ih =>
    have hp : 0 < (i:ℝ) := by exact_mod_cast (hk.trans_le hi)
    have e := power_support (k := i+1) (by omega) (show 0 < 1/(i:ℝ) by positivity)
    rw [show ((i+1:ℕ):ℝ)*(1/i) = 1+1/(i:ℝ) by push_cast; field_simp,
      pow_succ (1+1/(i:ℝ)) (i+1), mul_comm _ (1+1/(i:ℝ))] at e
    exact (le_of_mul_le_mul_left e (by positivity)).trans ih

theorem Root.scale_bound (w : g.Root) : g.D ≤ g.scale^(g.B+1) := by
  obtain ⟨k,hk,b,h⟩ := w.no_refill
  let x := g.a/g.B
  have p : 0 < x := div_pos g.apos g.bpos
  have q : 0 < (g.B:ℝ) := g.bpos
  have z : g.scale = (1+x)/(1+1/(g.B:ℝ)) := by
    unfold scale x
    field_simp
  rw [z, div_pow]
  apply h.trans
  apply (le_div_iff₀ (by positivity)).mpr
  rw [show (1+x)^(g.B+1) = (1+x)^(k+1)*(1+x)^(g.B-k) by
    rw [← pow_add,show k+1+(g.B-k)=g.B+1 by omega], mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (power_anti hk b) (show 0 ≤ (k:ℝ)*x by positivity)).trans
      (power_support hk p)) (by positivity)

end Admission.Game
