import Admission.Table
import Admission.Necessity

/-! The trees rooted at all balances can be closed simultaneously. -/
namespace Admission.Game
open Finset
variable {g : Game} {n : ℕ}

theorem Root.expand (w : g.Root) (b : n ≤ g.B) :
    g.Expanded (g.depth+1) n (g.anchor n) := by
  obtain ⟨t,Q,m⟩ := (w.anchor_live b).normalize (w.anchor_rise b)
  have c : g.Upper Q g.D := by
    intro i hi
    exact m.cap i g.D (((w.anchor_upper b) i hi).trans (add_le_add_right
      (w.mark_price b).2 _)) m.price.2
  apply m.join b
  · have j : g.Upper (topup Q) g.D := by
      intro i hi
      cases i with
      | zero => exact le_add_of_nonneg_right g.dpos.le
      | succ i => exact c _ (by omega)
    have f : g.refill n ≤ g.B := min_le_left _ _
    exact (w.funded f j).tree w f m.live.fill m.rise.topup
  · intro hn
    have j : g.Upper (g.pay Q t) g.D := by
      intro i hi
      have e := skip_cap (g := g) (c i hi) m.price.2
      simp only [pay,plus]
      linarith
    have u : n-1 ≤ g.B := by omega
    exact (w.funded u j).tree w u (m.accepted hn) (m.rise.skip.plus _)

theorem Root.certified (w : g.Root) : g.Certified := by
  classical
  have ex (i : ℕ) : ∃ S : Rows, S.card ≤ 2^(g.depth+1) ∧ g.PartialTable S ∧
      (i ≤ g.B → g.Cover S i (g.anchor i)) := by
    by_cases h : i ≤ g.B
    · obtain ⟨S,a,b,c⟩ := w.expand h
      exact ⟨S,a.le,b,fun _ => c⟩
    · exact ⟨∅,by simp,by intro u e; simp at e,fun e => False.elim (h e)⟩
  choose F h using ex
  let U := (range (g.B+1)).biUnion F
  have sub {i : ℕ} (b : i ≤ g.B) : F i ⊆ U :=
    fun _ e => mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),e⟩
  have back {i : ℕ} {P : Row} (b : i ≤ g.B) (r : g.Below (g.anchor i) P) :
      g.Cover U i P := ((h i).2.2 b).lift (sub b) r
  refine ⟨U,?_,back le_rfl w.anchor_full,?_⟩
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _i ∈ range (g.B+1), (2:ℕ)^(g.depth+1) :=
        Finset.sum_le_sum fun i _ => (h i).1
      _ = _ := by simp [sizeBound]
  · intro u hu
    obtain ⟨i,bi,e⟩ := mem_biUnion.mp hu
    have b : i ≤ g.B := Nat.le_of_lt_succ (mem_range.mp bi)
    apply ((h i).2.1 u e).map
    intro j P z
    rcases z with v | ⟨l,v⟩
    · exact v.lift (sub b) (fun _ _ => le_rfl)
    · exact back l v

theorem Achievable.certified (a : g.Achievable) : g.Certified := a.root.certified

end Admission.Game
