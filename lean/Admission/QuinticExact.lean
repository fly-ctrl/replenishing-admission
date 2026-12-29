import Admission.QuinticTable
import Admission.Frontier

/-! A matching optimal factor, defined by a quintic, for four units. -/
namespace Admission.Game.Four

variable {x : ℝ} {g : Game}

theorem Solution.witness (s : Solution x) (b : g.B = 4) (d : g.D = 6) (a : g.a = x) :
    g.Competitive ((grid.machine g.a).policy grid.start) := by
  subst x
  exact (Grid.sound grid_valid (g := g) b d s).correct

theorem Solution.suff (s : Solution x) (b : g.B = 4) (d : g.D = 6)
    (e : x ≤ g.a) : g.Achievable := by
  let u : Game := {g with a := x, ratio := by linarith [s.bands.1]}
  have v : u.Achievable := ⟨_, s.witness (g := u) b d rfl⟩
  exact v.stretch (h := g) rfl e (mul_le_mul_of_nonneg_left e g.dpos.le)

theorem Solution.opt (s : Solution x) (b : g.B = 4) (d : g.D = 6) :
    g.optimum = x := by
  obtain ⟨h,c,u,e,v⟩ := g.optimum_isLeast.1
  let z : Game := {g with a := x, ratio := by linarith [s.bands.1]}
  exact le_antisymm (g.optimum_isLeast.2 ⟨z,rfl,rfl,rfl,s.suff (g := z) b d le_rfl⟩)
    ((s.necessary (c.trans b) (u.trans d) v).trans e.le)

theorem four_exact : ∃ x : ℝ, 3 < x ∧ x < 4 ∧ poly x = 0 ∧
    (∀ y, 3 ≤ y → poly y = 0 → y = x) ∧
    ∀ h : Game, h.B = 4 → h.D = 6 → (h.Achievable ↔ x ≤ h.a) ∧ h.optimum = x := by
  obtain ⟨x,s⟩ := exists_solution
  exact ⟨x,by linarith [s.bands.1],by linarith [s.bands.2],s.root,
    fun _ l r => s.unique l r,
    fun _ b d => ⟨⟨s.necessary b d,s.suff b d⟩,s.opt b d⟩⟩

end Admission.Game.Four
