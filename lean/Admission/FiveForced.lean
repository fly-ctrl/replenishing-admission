import Admission.FiveLoop

/-! Forced contacts on the initial path and two distinct stock-three
    states whose prices alone would not distinguish them. -/
namespace Admission.Game.Five
variable {σ : Type} [Fintype σ] {M : Device σ} {s : σ}

theorem after_one (w : five.Lawful M) (v : Node M s 1) (small : amount M s 5 ≤ 2823080) :
    fee M s = 542900 ∧ (∃ e, Node M e 0 ∧ amount M e 5 ≤ 5537580) ∧
    ∃ u, Node M u 2 ∧ fee M u = 108580 ∧ amount M u 1 ≤ 108580 := by
  obtain ⟨e,b,down⟩ := v.buy w (by linarith)
  have le : 5537580 ≤ amount M s 5+5*fee M s := by
    have t : 70577*five.cost 0 ≤ amount M e 5 := b.last
    rw [contact.1] at t
    exact t.trans (down _ le_rfl)
  have f : 542900 ≤ fee M s := by linarith
  have gt : 70577 < fee M s := by linarith
  obtain ⟨u,n,up⟩ := v.up w (by decide)
  have y := v.tail w gt 4 (by decide)
  have z := v.tail w gt 0 (by decide)
  have j := up 1 (by decide)
  have k := up 5 le_rfl
  norm_num at y z j k
  have cost : 70577*five.cost 1 ≤ amount M u 5 + 5*fee M u := n.bill w (by linarith)
  rw [contact.2] at cost
  have high : 108580 ≤ fee M u := by linarith
  have cap := n.slope w (by linarith) 1 (by decide)
  norm_num at cap
  have h := n.nn 0 (by decide)
  exact ⟨by linarith,⟨e,b,by linarith [down 5 le_rfl]⟩,u,n,by linarith,by linarith⟩

theorem separate (w : five.Lawful M) (v : Node M s 3)
    (a : amount M s 5 ≤ 1129232) (b : amount M s 2 ≤ 108580) : False := by
  have l : fee M s = 70577 := by
    by_contra h
    have hi := (bottom M s).lt_of_ne (Ne.symm h)
    have q := v.slope w hi 2 (by decide)
    norm_num at q
    linarith [v.nn 0 (by decide)]
  obtain ⟨u,n,d⟩ := v.buy w (by linarith)
  have k := d 5 le_rfl
  have m := d 2 (by decide)
  have cost : 70577*five.cost 1 ≤ amount M u 5 + 5*fee M u := n.bill w (by linarith)
  rw [contact.2] at cost
  have e := n.slope w (by linarith) 2 (by decide)
  norm_num at e
  linarith [n.nn 0 (by decide)]

def Split (M : Device σ) : Prop :=
  ∃ i j, Node M i 3 ∧ Node M j 3 ∧ fee M i = 70577 ∧ fee M j = 70577 ∧ i ≠ j

theorem split_states (w : five.Lawful M) (v : Node M s 2)
    (a : amount M s 5 ≤ 1411540) (p : fee M s = 282308)
    {u : σ} (z : Node M u 2) (q : fee M u = 108580) (l : amount M u 1 ≤ 108580) :
    Split M := by
  obtain ⟨i,x,f⟩ := v.up w (by decide)
  obtain ⟨j,y,h⟩ := z.up w (by decide)
  have r := v.tail w (by linarith) 4 (by decide)
  have e := v.tail w (by linarith) 0 (by decide)
  have t := z.slope w (by linarith) 1 (by decide)
  have f1 := f 1 (by decide)
  have f5 := f 5 le_rfl
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  norm_num at r e t f1 f5 h1 h2
  refine ⟨i,j,x,y,le_antisymm (x.low w le_rfl (by linarith)) (bottom M i),
    le_antisymm (y.low w le_rfl (by linarith)) (bottom M j),?_⟩
  rintro rfl
  exact separate w x (by linarith) (by linarith)

theorem initial (w : five.Lawful M) (v : five.Competitive (M.policy M.start)) :
    Has M 5 70577 ∧ Has M 4 70577 ∧ Has M 3 141154 ∧ Has M 2 282308 ∧
    Has M 1 542900 ∧ Has M 2 108580 ∧ Split M ∧
    ∃ e, Node M e 0 ∧ amount M e 5 ≤ 5537580 := by
  obtain ⟨s,h5,u5⟩ := full w v
  have p5 := h5.cap w le_rfl (by linarith)
  obtain ⟨t,h4,e4⟩ := h5.buy w (by linarith)
  have u4 := e4 5 le_rfl
  have p4 := h4.cap w le_rfl (by linarith)
  obtain ⟨r,h3,e3⟩ := h4.buy w (by linarith)
  have u3 := e3 5 le_rfl
  have p3 := h3.cap w (u := 141154) (by norm_num) (by linarith)
  obtain ⟨ab,h2,e2⟩ := h3.buy w (by linarith)
  have u2 := e2 5 le_rfl
  have p2 := h2.cap w (u := 282308) (by norm_num) (by linarith)
  obtain ⟨one,h1,e1⟩ := h2.buy w (by linarith)
  have u1 := e1 5 le_rfl
  have lo : 2823080 ≤ amount M one 5 := contact.2.ge.trans h1.last
  obtain ⟨high,empty,other,f,q,a⟩ := after_one w h1 (by linarith)
  have price2 : fee M ab = 282308 := by linarith
  exact ⟨⟨s,h5,le_antisymm p5 (bottom _ _)⟩, ⟨t,h4,le_antisymm p4 (bottom _ _)⟩,
    ⟨r,h3,by linarith⟩,⟨ab,h2,price2⟩,⟨one,h1,high⟩,⟨other,f,q⟩,
    split_states w h2 (by linarith) price2 f q a,empty⟩

end Admission.Game.Five
