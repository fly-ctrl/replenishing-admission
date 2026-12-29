import Admission.Equivalence

/-! The adversary has a finite rational decision tree. It observes purchases,
    and chooses no comparator bits. Those may depend on the completed branch. -/
namespace Admission

inductive Trial where
  | stop
  | refill (u : Trial)
  | ask (p : ℚ) (reject accept : Trial)

namespace Game
variable {g : Game} {k n : ℕ} {P : Row} {p : ℝ}

theorem rational_bid (hp : g.Price p) (no : ¬g.Ok k n (g.skip P p))
    (yes : 0 < n → ¬g.Ok k (n-1) (g.pay P p)) :
    ∃ q : ℚ, g.Price q ∧ ¬g.Ok k n (g.skip P q) ∧
      (0 < n → ¬g.Ok k (n-1) (g.pay P q)) := by
  have fail : ¬∀ ε : ℝ, 0 < ε → g.Ok k n (plus (g.skip P p) ε) :=
    fun h => no (Ok.closed h)
  push Not at fail
  obtain ⟨δ,d,f⟩ := fail
  have rat : ∃ q : ℚ, 1 ≤ (q:ℝ) ∧ (q:ℝ) ≤ p ∧ p - δ < (q:ℝ) := by
    rcases lt_or_eq_of_le hp.1 with l | l
    · obtain ⟨q,a,b⟩ := exists_rat_btwn (max_lt l (sub_lt_self p d))
      exact ⟨q,((max_lt_iff.mp a).1).le,b.le,(max_lt_iff.mp a).2⟩
    · exact ⟨1,by simp,by rw [Rat.cast_one,l],by rw [Rat.cast_one,l]; linarith⟩
  obtain ⟨q,l,u,close⟩ := rat
  refine ⟨q,⟨l,u.trans hp.2⟩,?_,fun e r => yes e (r.mono (g.pay_increasing _ u))⟩
  intro w
  apply f
  apply w.mono
  intro x _
  simp only [skip,plus]
  split
  · rw [← min_add_add_right]
    exact min_le_min (by linarith) (by linarith)
  · linarith

/-- Every node of the tree uses a legal price, even off the realised path. -/
def Legal (g : Game) : Trial → Prop
  | .stop => True
  | .refill t => g.Legal t
  | .ask p u v => g.Price p ∧ g.Legal u ∧ g.Legal v

def Follows (g : Game) (n : ℕ) (f : Policy) : Trial → List Step → Prop
  | .stop, [] => True
  | .refill t, .fill :: w => g.Follows (g.refill n) (after f .fill) t w
  | .ask p u v, .bid q _ :: w => q = (p:ℝ) ∧
    if f [] q = true ∧ 0 < n then g.Follows (n-1) (after f (.bid q)) v w
    else g.Follows n (after f (.bid q)) u w
  | _, _ => False

def Beats (g : Game) (n : ℕ) (P : Row) (t : Trial) : Prop :=
  g.Legal t ∧ ∀ f : Policy, ∃ x ≤ g.B, ∃ w, g.Valid w ∧ g.Follows n f t w ∧
    P x + g.a*g.online n f w < g.offline x w

theorem stop_beats (neg : ¬g.Nonneg P) : g.Beats n P .stop := by
  unfold Nonneg at neg
  push Not at neg
  obtain ⟨x,hx,e⟩ := neg
  exact ⟨trivial, fun _ => ⟨x,hx,[],trivial,trivial,by simpa [online,offline] using e⟩⟩

theorem refill_beats {t : Trial} (z : g.Beats (g.refill n) (topup P) t) :
    g.Beats n P (.refill t) := by
  refine ⟨z.1,?_⟩
  intro f
  obtain ⟨x,hx,w,hw,v,l⟩ := z.2 (after f .fill)
  refine ⟨x-1,by omega,.fill :: w,hw,v,?_⟩
  exact lt_of_lt_of_le l (g.offline_mono (y := g.refill (x-1)) (by unfold refill; omega) hw)

theorem bid_deficit {f : Policy} {m : ℕ} {c : ℝ} {w : List Step} {x : ℕ}
    (hx : x ≤ g.B)
    (deficit : plus (g.skip P p) (g.a*c) x + g.a*g.online m (after f (.bid p)) w < g.offline x w)
    (on : ∀ z, g.online n f (.bid p z :: w) = c + g.online m (after f (.bid p)) w) :
    ∃ y ≤ g.B, ∃ z, P y + g.a*g.online n f (.bid p z :: w) <
      g.offline y (.bid p z :: w) := by
  simp only [plus,skip] at deficit
  split at deficit
  · rename_i lt
    rcases min_choice (P x) (P (x+1)-p) with u | u
    · refine ⟨x,hx,false,?_⟩
      rw [u] at deficit
      simp only [on,offline,Bool.false_eq_true,false_and,↓reduceIte]
      linarith
    · refine ⟨x+1,lt,true,?_⟩
      rw [u] at deficit
      simp only [on,offline,Nat.zero_lt_succ,and_self,↓reduceIte,Nat.add_sub_cancel]
      linarith
  · refine ⟨x,hx,false,?_⟩
    simp only [on,offline,Bool.false_eq_true,false_and,↓reduceIte]
    linarith

theorem ask_beats {u v : Trial} {q : ℚ} (price : g.Price q)
    (no : g.Beats n (g.skip P q) u) (leg : g.Legal v)
    (yes : 0 < n → g.Beats (n-1) (g.pay P q) v) : g.Beats n P (.ask q u v) := by
  refine ⟨⟨price,no.1,leg⟩,?_⟩
  intro f
  by_cases b : f [] q = true ∧ 0 < n
  · obtain ⟨x,hx,w,hw,t,l⟩ := (yes b.2).2 (after f (.bid q))
    obtain ⟨y,hy,z,d⟩ := bid_deficit (n := n) (f := f) (m := n-1) (p := q)
      (P := P) (c := q) hx l (fun _ => by rw [online,if_pos b])
    exact ⟨y,hy,.bid q z :: w,⟨price,hw⟩,⟨rfl,by rw [if_pos b]; exact t⟩,d⟩
  · obtain ⟨x,hx,w,hw,t,l⟩ := no.2 (after f (.bid q))
    obtain ⟨y,hy,z,d⟩ := bid_deficit (n := n) (f := f) (m := n) (p := q)
      (P := P) (c := 0) (w := w) hx (by simpa only [plus,mul_zero,add_zero] using l)
      (fun _ => by rw [online,if_neg b,zero_add])
    exact ⟨y,hy,.bid q z :: w,⟨price,hw⟩,⟨rfl,by rw [if_neg b]; exact t⟩,d⟩

theorem fail_beats (bad : ¬g.Ok k n P) : ∃ t, g.Beats n P t := by
  induction k generalizing n P with
  | zero => exact ⟨_,stop_beats bad⟩
  | succ k ih =>
    by_cases a : g.Nonneg P
    · by_cases b : g.Ok k (g.refill n) (topup P)
      · have h : ¬∀ p, g.Price p → g.Ok k n (g.skip P p) ∨
            (0 < n ∧ g.Ok k (n-1) (g.pay P p)) := fun h => bad ⟨a,b,h⟩
        push Not at h
        obtain ⟨p,hp,no,yes⟩ := h
        obtain ⟨q,l,d,e⟩ := rational_bid hp no yes
        obtain ⟨u,x⟩ := ih d
        by_cases c : 0 < n
        · obtain ⟨v,y⟩ := ih (e c)
          exact ⟨_,ask_beats l x y.1 (fun _ => y)⟩
        · exact ⟨_,ask_beats (v := .stop) l x trivial (fun t => False.elim (c t))⟩
      · obtain ⟨_,x⟩ := ih b
        exact ⟨_,refill_beats x⟩
    · exact ⟨_,stop_beats a⟩

theorem obstruction (g : Game) : ¬g.Achievable ↔ ∃ t, g.Beats g.B (flat 0) t := by
  constructor
  · intro h
    rw [horizon_iff,Root,Live] at h
    push Not at h
    obtain ⟨_,d⟩ := h
    exact fail_beats d
  · rintro ⟨_,h⟩ ⟨f,win⟩
    obtain ⟨x,hx,w,hw,_,d⟩ := h.2 f
    exact d.not_ge (g.root_bounds win x hx w hw)

end Game
end Admission
