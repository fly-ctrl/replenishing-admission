import Admission.Turnover

/-! A matching upper bound on the admissible price span at B = a = 5. -/
namespace Admission.Game

noncomputable def fiveSpan : ℝ := 1046900/70577
variable {g : Game}

theorem Root.five_cost (w : g.Root) (b : g.B = 5) (a : g.a = 5) :
    g.cost 1 ≤ 40 := by
  have h : g.cost 5 ≤ 0 := by simpa only [b] using w.cost_full.le
  have u := w.advance (by decide) (by omega) h (p := 1) le_rfl (by norm_num [b])
  have h4 : g.cost 4 ≤ 5 := by norm_num [a] at u; exact u
  have v := w.advance (by decide) (by omega) h4 (p := 1) le_rfl (by norm_num [b])
  have h3 : g.cost 3 ≤ 10 := by norm_num [a] at v; exact v
  have r := w.advance (by decide) (by omega) h3 (p := 2) (by norm_num) (by norm_num [b])
  have h2 : g.cost 2 ≤ 20 := by norm_num [a] at r; exact r
  have s := w.advance (by decide) (by omega) h2 (p := 4) (by norm_num) (by norm_num [b])
  norm_num [a] at s
  exact s

theorem Root.five_return (w : g.Root) (b : g.B = 5) (a : g.a = 5)
    (d : fiveSpan ≤ g.D) : 26 * g.cost 0 ≤ 51 * g.cost 1 := by
  have lo := w.cost_floor
  have step := g.cost_step (n := 1) one_pos
  norm_num [b, a] at lo step
  have h : 5 < g.mark 1 := by
    unfold fiveSpan at d
    linarith [w.five_cost b a]
  have act := g.mark_act (n := 1) one_pos (by linarith)
  have f := (w.as_roof g.cap (.inl (by linarith))).fill
  rw [show g.refill 1 = 2 from min_eq_right (by omega)] at f
  obtain ⟨t,Q,m⟩ := f.normalize (g.roof_rise _ (w.mark_price g.cap)).topup
  have e := m.cost_buy (by decide)
  have u := m.smaller 1 g.cap
  norm_num [a, b, topup, roof] at e u act
  have hi : 1 < t := by linarith
  linarith [m.live.nn 0 (Nat.zero_le _), m.floor hi 0 g.cap]

theorem Root.five_contacts (w : g.Root) (b : g.B = 5) (a : g.a = 5)
    (h : fiveSpan ≤ g.D) :
    g.D ≤ fiveSpan ∧ 70577*g.cost 0 = 5537580 ∧ 70577*g.cost 1 = 2823080 := by
  have r := w.five_return b a h
  have s := w.five_cost b a
  have z : g.cost 0 - 5*g.D ≤ 303080/70577 := by unfold fiveSpan at h; linarith
  have c : 2 ≤ g.B := by omega
  unfold fiveSpan at h ⊢
  have r1 := w.start_region.push g.cap c (209380/70577) (93700/70577)
    (by norm_num) (by norm_num [a]; linarith) (by norm_num) (by norm_num [a,b]; linarith)
  have r2 := r1.push (by omega) c (325060/70577) (121460/70577)
    (by norm_num) (by norm_num [a]; linarith) (by norm_num) (by norm_num [a,b]; linarith)
  have r3 := r2.push (by omega) c (412980/70577) (139940/70577)
    (by norm_num) (by norm_num [a]; linarith) (by norm_num) (by norm_num [a,b]; linarith)
  have r4 := r3.push (by omega) c (482420/70577) (148900/70577)
    (by norm_num) (by norm_num [a]; linarith) (by norm_num) (by norm_num [a,b]; linarith)
  have v := r4.last (by omega)
  norm_num [a] at v
  exact ⟨by linarith,by linarith,by linarith⟩

theorem Root.five_bound (w : g.Root) (b : g.B = 5) (a : g.a = 5) :
    g.D ≤ fiveSpan :=
  (le_total g.D fiveSpan).elim id (fun h => (w.five_contacts b a h).1)

end Admission.Game
