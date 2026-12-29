import Admission.Frontier
import Admission.FiveBound
import Admission.FiveTable

/-! Exact five-unit endpoint and optimum, against all deterministic policies. -/
namespace Admission.Game

noncomputable def five : Game :=
  ⟨5,fiveSpan,5,by decide,by norm_num [fiveSpan],by norm_num⟩

theorem five_witness : five.Competitive
    ((fiveTable.engine 70577).policy fiveTable.start) := by
  exact (Chart.sound fiveTable_valid (by decide) (by decide) five rfl
    (by norm_num [five,fiveSpan]) (by norm_num [five])).correct

theorem five_endpoint (g : Game) (b : g.B = 5) (a : g.a = 5) :
    g.endpoint = fiveSpan := by
  obtain ⟨h,c,r,d,w⟩ := g.endpoint_isGreatest.1
  have win : five.Achievable := ⟨_,five_witness⟩
  exact le_antisymm (d.ge.trans (w.root.five_bound (c.trans b) (r.trans a)))
    (g.endpoint_isGreatest.2 ⟨five,b.symm,a.symm,rfl,win⟩)

theorem five_optimum (g : Game) (b : g.B = 5) (d : g.D = fiveSpan) :
    g.optimum = 5 := by
  have e : five.optimum = 5 := optimal_at_endpoint (five_endpoint five rfl rfl)
  exact (le_antisymm (factor_le (h := five) b.symm d.le).1
    (factor_le (g := five) b d.ge).1).trans e

theorem five_iff (g : Game) (b : g.B = 5) (a : g.a = 5) :
    g.Achievable ↔ g.D ≤ 1046900/70577 := by
  rw [span_iff, five_endpoint g b a]
  rfl

theorem five_price_iff (g : Game) (b : g.B = 5) (d : g.D = 1046900/70577) :
    g.Achievable ↔ 5 ≤ g.a := by
  rw [factor_iff, five_optimum g b d]

end Admission.Game
