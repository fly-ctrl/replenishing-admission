import Admission.Safety

/-! Transporting one unit and checking an entire interval of offers. -/
namespace Admission.Game
variable {g : Game} {n m k : ℕ} {P Q : Row} {p t : ℝ}

theorem Ok.lose (h : g.Ok k m P) (le : n ≤ m) (d : m ≤ n+1) :
    g.Ok k n (plus P (g.a * g.D)) := by
  induction k generalizing m n P with
  | zero =>
    exact fun x hx => add_nonneg (h.nn x hx) (mul_nonneg g.apos.le g.dpos.le)
  | succ k ih =>
    rw [Ok] at h ⊢
    refine ⟨fun x hx => add_nonneg (h.1 x hx) (mul_nonneg g.apos.le g.dpos.le),
      ih h.2.1 (by unfold refill; omega) (by unfold refill; omega), ?_⟩
    intro p hp
    rw [skip_plus, pay_plus]
    rcases h.2.2 p hp with r | ⟨hm, r⟩
    · exact .inl (ih r le d)
    by_cases e : 0 < n
    · exact .inr ⟨e, ih r (by omega) (by omega)⟩
    have he : m - 1 = n := by omega
    rw [he] at r
    exact .inl (r.mono (fun x _ => add_le_add_right (mul_le_mul_of_nonneg_left hp.2 g.apos.le) _))

theorem Live.lose (h : g.Live (n+1) P) : g.Live n (plus P (g.a*g.D)) :=
  fun k => (h k).lose (by omega) le_rfl

theorem Live.top (h : g.Live n P) (hn : 0 < n) : g.Live (n-1) (g.pay P g.D) := by
  rcases h.move ⟨g.upper, le_rfl⟩ with q | q
  · exact fun k => (q k).lose (by omega) (by omega)
  · exact q.2

theorem Slope.skip_eq (h : g.Slope P t) (hp : p ≤ t) : g.skip P p = P := by
  funext x
  unfold skip
  split
  · rename_i e
    exact min_eq_left (by linarith [h x e])
  · rfl

theorem Slope.pay_eq (h : g.Slope P t) : g.pay P t = plus P (g.a*t) := by
  rw [pay, h.skip_eq le_rfl]

theorem pay_increasing (g : Game) (P : Row) (ht : t ≤ p) : g.Below (g.pay P t) (g.pay P p) := by
  have u := mul_nonneg (sub_nonneg.mpr g.ratio) (sub_nonneg.mpr ht)
  have v := mul_le_mul_of_nonneg_left ht g.apos.le
  intro x _
  simp only [pay, plus, skip]
  split
  · have b := min_le_right (P x) (P (x+1)-t)
    have c := min_le_left (P x) (P (x+1)-t)
    rcases le_total (P x) (P (x+1)-p) with l | l
    · rw [min_eq_left l]
      linarith
    · rw [min_eq_right l]
      linarith
  · exact add_le_add_right v _

theorem Ok.threshold (nn : g.Nonneg P) (_ht : g.Price t) (hn : 0 < n)
    (hs : 1 < t → g.Slope P t)
    (fill : g.Ok k (g.refill n) (topup P))
    (buy : g.Ok k (n-1) (g.pay P t)) (old : g.Ok k n P) : g.Ok (k+1) n P := by
  rw [Ok]
  refine ⟨nn, fill, ?_⟩
  intro p hp
  rcases lt_or_ge p t with h | h
  · rw [(hs (lt_of_le_of_lt hp.1 h)).skip_eq h.le]
    exact .inl old
  · exact .inr ⟨hn, buy.mono (pay_increasing g P h)⟩

theorem Live.threshold (nn : g.Nonneg P) (ht : g.Price t) (hn : 0 < n)
    (hs : 1 < t → g.Slope P t) (fill : g.Live (g.refill n) (topup P))
    (buy : g.Live (n-1) (g.pay P t)) : g.Live n P := by
  intro k
  induction k with
  | zero => exact nn
  | succ k ih => exact Ok.threshold nn ht hn hs (fill k) (buy k) ih

end Admission.Game
