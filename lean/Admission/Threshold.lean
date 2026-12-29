import Admission.Flood
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! A scalar stopping argument for the least threshold. No a priori normal
form, memory bound, or regularity of the price response is assumed. -/
namespace Admission.Game
variable {g : Game} {P : Row} {n : ℕ} {p t : ℝ}

def tests (g : Game) (n : ℕ) (P : Row) : Set ℝ :=
  {t | g.Price t ∧ g.Live n (g.sat P t) ∧
    ∀ u, 1 ≤ u → u < t → ¬ g.Live (n-1) (plus (g.sat P u) (g.a*u))}

theorem tests_bdd (g : Game) (n : ℕ) (P : Row) : BddAbove (g.tests n P) :=
  ⟨g.D, fun _ h => h.1.2⟩

theorem tests_sup (hn : (g.tests n P).Nonempty) :
    sSup (g.tests n P) ∈ g.tests n P := by
  let t := sSup (g.tests n P)
  have bd := g.tests_bdd n P
  obtain ⟨w, hw⟩ := hn
  have ht : g.Price t :=
    ⟨hw.1.1.trans (le_csSup bd hw), csSup_le ⟨w,hw⟩ fun _ h => h.1.2⟩
  refine ⟨ht, Live.closed ?_, ?_⟩
  · intro ε he
    have b : t - ε/g.B < t := sub_lt_self _ (div_pos he g.bpos)
    obtain ⟨u, hu, e⟩ := exists_lt_of_lt_csSup (s := g.tests n P) ⟨w,hw⟩ b
    have e' : (g.B:ℝ)*(t-u) ≤ ε := by
      have v := (lt_div_iff₀ g.bpos).mp (show t-u < ε/g.B by linarith)
      linarith
    apply hu.2.1.mono
    exact (g.flood_close P (show u ≤ t from le_csSup bd hu) g.B).trans
      (fun x _ => add_le_add_right e' _)
  · intro u hl hu
    obtain ⟨q, hq, e⟩ := exists_lt_of_lt_csSup (s := g.tests n P) ⟨w,hw⟩ hu
    exact hq.2.2 u hl e

theorem tests_can_buy (hn : 0 < n) (ht : t ∈ g.tests n P)
    (hmax : ∀ w ∈ g.tests n P, w ≤ t) :
    g.Live (n-1) (plus (g.sat P t) (g.a*t)) := by
  by_cases top : t = g.D
  · subst t
    rw [← (g.sat_slope _ _).pay_eq]
    exact ht.2.1.top hn
  refine Live.closed ?_
  intro ε he
  let u := min g.D (t + ε/g.a)
  have tu : t < u := lt_min (lt_of_le_of_ne ht.1.2 top)
    (lt_add_of_pos_right _ (div_pos he g.apos))
  have hu : g.Price u := ⟨ht.1.1.trans tu.le, min_le_left _ _⟩
  have small : g.a*u ≤ g.a*t + ε := by
    have r := (le_div_iff₀ g.apos).mp (show u-t ≤ ε/g.a from
      sub_le_iff_le_add'.mpr (min_le_right _ _))
    linarith
  by_contra bad
  have no : ¬ g.Live (n-1) (plus (g.sat P t) (g.a*u)) := by
    intro k
    apply bad
    apply k.mono
    intro x _
    simp only [plus]
    linarith
  apply tu.not_ge
  apply hmax
  refine ⟨hu, ?_, ?_⟩
  · apply (ht.2.1.sat_of_no_room hu no).mono
    exact (g.flood_le P t g.B).flood le_rfl g.B
  · intro v hv vu k
    rcases lt_or_ge v t with vt | vt
    · exact ht.2.2 v hv vt k
    · exact no (k.mono ((g.sat_anti P vt).plus (mul_le_mul_of_nonneg_left vu.le g.apos.le)))

/-- This single action rejects all offers below t, without changing state. -/
structure Normal (g : Game) (n : ℕ) (P : Row) (t : ℝ) (Q : Row) : Prop where
  price : g.Price t
  live : g.Live n Q
  smaller : g.Below Q P
  last : Q g.B = P g.B
  rise : g.Rise Q
  floor : 1 < t → g.Slope Q t
  cap : ∀ i h, P (i+1) ≤ P i+h → t ≤ h → Q (i+1) ≤ Q i+h
  accepted : 0 < n → g.Live (n-1) (g.pay Q t)
  minimal : 0 < n → ∀ u, 1 ≤ u → u < t → ¬ g.Live (n-1) (plus Q (g.a*u))
  empty : n = 0 → t = g.D
  closed : n = 0 → g.Slope Q g.D

theorem Live.normalize (w : g.Live n P) (r : g.Rise P) :
    ∃ t Q, g.Normal n P t Q := by
  by_cases hn : 0 < n
  · by_cases e : g.Live (n-1) (g.pay P 1)
    · refine ⟨1, P, ⟨le_rfl, g.upper⟩, w, fun _ _ => le_rfl, rfl, r, ?_,
        fun _ _ h _ => h, fun _ => e, ?_, ?_, ?_⟩
      · intro z; exact False.elim (lt_irrefl _ z)
      · intro _ u hu ul; exact False.elim (ul.not_ge hu)
      · intro he; omega
      · intro he; omega
    have h1 : (1:ℝ) ∈ g.tests n P :=
      ⟨⟨le_rfl,g.upper⟩, w.flood ⟨le_rfl,g.upper⟩ (fun _ => e) _,
        fun _ h u => False.elim (u.not_ge h)⟩
    let t := sSup (g.tests n P)
    have ht : t ∈ g.tests n P := tests_sup ⟨1,h1⟩
    have buy := tests_can_buy hn ht (fun _ u => le_csSup (g.tests_bdd n P) u)
    refine ⟨t, g.sat P t, ht.1, ht.2.1, g.flood_le _ _ _, g.flood_last _ _ _,
      r.flood, fun _ => g.sat_slope _ _, fun _ _ h hp => flood_cap h hp, ?_, ?_, ?_, ?_⟩
    · intro _
      rw [(g.sat_slope P t).pay_eq]
      exact buy
    · intro _ u h u' l
      exact ht.2.2 u h u' (l.mono ((g.sat_anti P u'.le).plus le_rfl))
    · intro he; omega
    · intro he; omega
  · refine ⟨g.D, g.sat P g.D, ⟨g.upper, le_rfl⟩,
      w.flood ⟨g.upper,le_rfl⟩ (fun b => False.elim (hn b)) _,
      g.flood_le _ _ _, g.flood_last _ _ _, r.flood, fun _ => g.sat_slope _ _,
      fun _ _ h hp => flood_cap h hp, fun b => False.elim (hn b),
      fun b => False.elim (hn b), fun _ => rfl, fun _ => g.sat_slope _ _⟩

end Admission.Game
