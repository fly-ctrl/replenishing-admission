import Admission.Scale

/-! Structure of the canonical rows. A slack refill would contradict
minimality if a price mark went up with the online balance. -/
namespace Admission.Game
variable {g : Game} {n : ℕ} {s h t : ℝ} {P Q : Row}

theorem Root.anchor_last (w : g.Root) (b : n ≤ g.B) :
    g.anchor n g.B = g.cost n := by
  simp only [anchor, roof, sub_self, zero_mul, sub_zero, max_eq_right (w.cost_nn b)]

theorem mark_act (g : Game) (hn : 0 < n) (hi : 1 < g.mark n) :
    g.cost (n-1) = g.cost n + g.a * g.mark n := by
  unfold mark at *
  simp only [if_neg hn.ne'] at hi ⊢
  rw [max_eq_right (show 1 ≤ (g.cost (n-1)-g.cost n)/g.a from by
        rcases max_choice 1 ((g.cost (n-1)-g.cost n)/g.a) with c | c
        · linarith
        · linarith)]
  rw [mul_div_cancel₀ _ g.apos.ne']
  ring

theorem Root.roof_nonneg (w : g.Root) (b : n ≤ g.B) (hi : 1 < g.mark n ∨ n = 0) :
    g.Nonneg (g.roof (g.cost n) (g.mark n)) := by
  obtain ⟨_,_,e⟩ := (w.attain b).normalize (fun _ _ => le_rfl)
  intro x hx
  have d := (e.forced hi).bound hx
  rw [e.last] at d
  exact (e.live.nn _ hx).trans d

theorem Root.as_roof (w : g.Root) (b : n ≤ g.B) (hi : 1 < g.mark n ∨ n = 0) :
    g.Live n (g.roof (g.cost n) (g.mark n)) := by
  apply (w.anchor_live b).mono
  exact fun x hx => max_le (w.roof_nonneg b hi x hx) le_rfl

theorem roof_rise (g : Game) (s : ℝ) (p : g.Price h) : g.Rise (g.roof s h) := by
  intro x hx
  have e := g.roof_slope s h x hx
  linarith [p.1]

theorem roof_upper (g : Game) (s h : ℝ) : g.Upper (g.roof s h) h := by
  intro x _
  simp only [roof, Nat.cast_add, Nat.cast_one]
  linarith

theorem Root.strict (w : g.Root) (d : 1 < g.D) : 1 < g.a := by
  by_contra! u
  have v := w.scale_bound
  have q : g.scale = 1 := by
    rw [scale,le_antisymm u g.ratio,div_self (by positivity)]
  rw [q,one_pow] at v
  exact d.not_ge v

theorem Normal.less_or_mark (m : g.Normal n P t Q) (w : g.Root) (b : n ≤ g.B)
    (c : g.Upper P h) (strict : 1 < g.a) :
    t ≤ g.mark n ∨ t < h := by
  by_cases a : t < h
  · exact .inr a
  have le : h ≤ t := le_of_not_gt a
  have u : g.Upper Q t := fun x hx =>
    m.cap x t ((c x hx).trans (add_le_add_right le _)) le_rfl
  rcases m.contract w b m.price le_rfl u with z | z
  · exact .inl z
  · exfalso
    have e := mul_pos (sub_pos.mpr strict) (show 0 < t by linarith [m.price.1])
    linarith

theorem Normal.afford (m : g.Normal n P t Q) (hn : 0 < n) :
    g.Live (n-1) (plus P (g.a*t)) :=
  (m.accepted hn).mono (((g.skip_le Q t).trans m.smaller).plus le_rfl)

theorem Root.roof_child (w : g.Root) (b : n ≤ g.B) (hn : 0 < n) (hi : 1 < g.mark n) :
    g.Live (n-1) (g.roof (g.cost (n-1)) (g.mark n)) := by
  have p := w.mark_price b
  obtain ⟨t,Q,m⟩ := (w.as_roof b (.inl hi)).normalize (g.roof_rise _ p)
  have v := m.less_or_mark w b (g.roof_upper _ _) (w.strict (hi.trans_le p.2))
  have le := v.elim id le_of_lt
  apply (m.afford hn).mono
  intro x _
  simp only [plus,roof,g.mark_act hn hi]
  nlinarith [g.apos]

theorem Root.mark_mono_step (w : g.Root) (b : n ≤ g.B) (hn : 0 < n) :
    g.mark n ≤ g.mark (n-1) := by
  by_contra! fail
  have smaller : n-1 ≤ g.B := by omega
  have hi := (w.mark_price smaller).1.trans_lt fail
  have p := w.mark_price b
  have strict := w.strict (hi.trans_le p.2)
  have nx : 0 < n-1 := by
    by_contra! v
    have e : g.mark (n-1) = g.D := by rw [mark, if_pos (by omega : n-1 = 0)]
    exact fail.not_ge (e.ge.trans' p.2)
  obtain ⟨t,Q,m⟩ := (w.roof_child b hn hi).normalize (g.roof_rise _ p)
  have lt : t < g.mark n :=
    (m.less_or_mark w smaller (g.roof_upper _ _) strict).elim
      (fun e => e.trans_lt fail) id
  let δ := min (g.a*(g.mark n-t)) ((g.a-1)*g.mark n)
  have pos : 0 < δ := lt_min (mul_pos g.apos (sub_pos.mpr lt))
    (mul_pos (sub_pos.mpr strict) (lt_trans one_pos hi))
  have d1 : δ ≤ g.a*(g.mark n-t) := min_le_left _ _
  have d2 : δ ≤ (g.a-1)*g.mark n := min_le_right _ _
  let s := g.cost (n-1) - δ
  have e := g.mark_act hn hi
  have fill : g.Below (g.roof (g.cost n) (g.mark n)) (topup (g.roof s (g.mark n))) := by
    intro x _
    have z : (x:ℝ) ≤ ((x-1:ℕ):ℝ)+1 := by exact_mod_cast (show x ≤ x-1+1 by omega)
    simp only [topup,roof,s]
    nlinarith
  have nn : g.Nonneg (g.roof s (g.mark n)) := by
    intro x hx
    have f := (w.roof_nonneg b (.inl hi) _ hx).trans (fill x hx)
    have l : x-1 ≤ x := by omega
    exact f.trans ((g.roof_rise _ p).le l hx)
  have up : g.Live (g.refill (n-1)) (topup (g.roof s (g.mark n))) := by
    rw [show g.refill (n-1)=n by unfold refill; omega]
    exact (w.as_roof b (.inl hi)).mono fill
  have dn : g.Live (n-1-1) (g.pay (g.roof s (g.mark n)) (g.mark n)) := by
    rw [roof_pay]
    apply (m.afford nx).mono
    intro x _
    simp only [plus,roof,s]
    linarith
  have low := (Live.threshold nn p nx (fun _ => g.roof_slope _ _) up dn).last (g.roof_rise _ p)
  simp only [roof, sub_self, zero_mul, sub_zero,s] at low
  linarith

end Admission.Game
