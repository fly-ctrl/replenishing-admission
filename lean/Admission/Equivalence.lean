import Admission.Assemble
import Admission.Machine

/-! The finite table theorem, with the full-history and machine definitions
both evaluated on the very same finite input. -/
namespace Admission.Game
variable {g : Game} {S : Rows} {n : ℕ} {P : Row}

theorem Cover.member (c : g.Cover S n P) :
    ∃ q : ↥S, q.val.stock = n ∧ g.Below q.val.row P := by
  obtain ⟨q,h,e,b⟩ := c
  exact ⟨⟨q,h⟩,e,b⟩

theorem Certificate.machine (c : g.Certificate S) :
    ∃ M : Machine (↥S), g.ProofRows M (fun q => q.val.row) := by
  classical
  obtain ⟨s,st,zt⟩ := c.start.member
  have ok (q : ↥S) := c.valid q.val q.property
  have fill (q : ↥S) := (ok q).fill.member
  choose up fu using fill
  have down (q : ↥S) : ∃ u : ↥S, 0 < q.val.stock →
      u.val.stock = q.val.stock-1 ∧ g.Below u.val.row (g.pay q.val.row q.val.price) := by
    by_cases e : 0 < q.val.stock
    · obtain ⟨v,l,b⟩ := ((ok q).buy e).member
      exact ⟨v,fun _ => ⟨l,b⟩⟩
    exact ⟨s,fun a => False.elim (e a)⟩
  choose dn fd using down
  let M : Machine (↥S) := ⟨s,fun q => q.val.stock,fun q => q.val.price,up,dn⟩
  exact ⟨M,⟨st,fun q => (ok q).bound,fun q => (ok q).price,
            fun q => (fu q).1,fun q h => (fd q h).1⟩,zt,
         fun q => (ok q).nn,fun q => (ok q).rise,fun q => (ok q).reject,
         fun q => (ok q).exhausted,fun q => (fu q).2,fun q h => (fd q h).2⟩

theorem Certified.implemented (c : g.Certified) : g.Implemented := by
  classical
  obtain ⟨S,b,v⟩ := c
  obtain ⟨M,m⟩ := v.machine
  exact ⟨↥S,inferInstance,M,by rwa [Fintype.card_coe],m.physical,m.correct⟩

theorem Implemented.achievable (m : g.Implemented) : g.Achievable := by
  obtain ⟨_,_,M,_,_,c⟩ := m
  exact ⟨M.policy M.start,c⟩

theorem finite_table_iff (g : Game) : g.Achievable ↔ g.Certified :=
  ⟨Achievable.certified, fun c => c.implemented.achievable⟩

theorem history_to_finite (g : Game) : g.Achievable ↔ g.Implemented :=
  ⟨fun a => a.certified.implemented, Implemented.achievable⟩

theorem horizon_iff (g : Game) : g.Achievable ↔ g.Root :=
  ⟨Achievable.root, fun h => h.certified.implemented.achievable⟩

/-- The existential direction is stated without a table as a hypothesis. -/
theorem finite_thresholds (g : Game) (any_policy : g.Achievable) :
    ∃ (σ : Type) (_ : Fintype σ) (M : Machine σ),
      Fintype.card σ ≤ (g.B+1) * 2^(4*g.B*g.B+g.B+1) ∧
      g.Physical M ∧
      ∀ w, g.Valid w →
        g.offline g.B w ≤ g.a * g.online g.B (M.policy M.start) w :=
  (history_to_finite g).mp any_policy

end Admission.Game
