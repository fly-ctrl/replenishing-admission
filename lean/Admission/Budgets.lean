import Admission.Obstruction
import Admission.Frontier

/-! The quantifier bridge for bounded supply. Separate policies may depend
on both the supply bound and a finite menu. Only the resulting single policy
must work for all real prices and unboundedly many refills. -/
namespace Admission

def units : List Step → ℕ
  | [] => 0
  | .fill :: w => units w + 1
  | .bid _ _ :: w => units w

def startsRun : List Step → ℕ
  | .fill :: _ => 0
  | _ => 1

/-- Count each maximal nonempty run of unit refills exactly once, at its end. -/
def batches : List Step → ℕ
  | [] => 0
  | .fill :: w => batches w + startsRun w
  | .bid _ _ :: w => batches w

theorem budget_bounds (w : List Step) : batches w ≤ units w ∧ units w ≤ w.length := by
  have r (v : List Step) : startsRun v ≤ 1 := by
    cases v with
    | nil => exact le_rfl
    | cons e _ => cases e <;> simp [startsRun]
  induction w with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons e w ih =>
    have u := r w
    cases e <;> simp only [batches,units,List.length_cons] <;> omega

def InMenu (S : Finset ℚ) : List Step → Prop
  | [] => True
  | .fill :: w => InMenu S w
  | .bid p _ :: w => (∃ q ∈ S, p = (q : ℝ)) ∧ InMenu S w

def Trial.menu : Trial → Finset ℚ
  | .stop => ∅
  | .refill t => t.menu
  | .ask p t u => insert p (t.menu ∪ u.menu)

def Trial.height : Trial → ℕ
  | .stop => 0
  | .refill t => t.height+1
  | .ask _ t u => max t.height u.height+1

namespace Game
variable {g : Game} {n : ℕ} {f : Policy} {w : List Step} {t : Trial}

theorem Follows.restricted {S : Finset ℚ} (v : g.Follows n f t w) (sub : t.menu ⊆ S) :
    w.length ≤ t.height ∧ InMenu S w := by
  induction t generalizing n f w with
  | stop =>
    cases w <;> simp_all [Follows,Trial.height,InMenu]
  | refill t ih =>
    cases w with
    | nil => exact False.elim v
    | cons e w =>
      cases e with
      | bid => exact False.elim v
      | fill =>
        obtain ⟨a,b⟩ := ih v sub
        exact ⟨Nat.add_le_add_right a _,b⟩
  | ask p t u ih jh =>
    cases w with
    | nil => exact False.elim v
    | cons e w =>
      cases e with
      | fill => exact False.elim v
      | bid q y =>
        simp only [Trial.menu, Finset.insert_subset_iff,Finset.union_subset_iff] at sub
        rw [Follows] at v
        obtain ⟨r,v⟩ := v
        refine ⟨?_,⟨p,sub.1,r⟩,?_⟩
        · split at v
          · exact Nat.add_le_add_right ((jh v sub.2.2).1.trans (le_max_right _ _)) _
          · exact Nat.add_le_add_right ((ih v sub.2.1).1.trans (le_max_left _ _)) _
        · split at v
          · exact (jh v sub.2.2).2
          · exact (ih v sub.2.1).2

def UniformTests (g : Game) (c : List Step → ℕ) : Prop :=
  ∀ (M : ℕ) (S : Finset ℚ), ∃ f : Policy, ∀ w, g.Valid w → c w ≤ M → InMenu S w →
    g.offline g.B w ≤ g.a * g.online g.B f w

theorem budget_iff (g : Game) (c : List Step → ℕ) (le : ∀ w, c w ≤ w.length) :
    g.UniformTests c ↔ g.Implemented := by
  rw [←history_to_finite]
  constructor
  · intro pass
    by_contra h
    obtain ⟨t,b⟩ := (obstruction g).mp h
    obtain ⟨p,y⟩ := pass t.height t.menu
    obtain ⟨x,hx,w,hw,v,bad⟩ := b.2 p
    obtain ⟨lim,inS⟩ := v.restricted (Finset.Subset.refl _)
    have safe := (g.offline_mono hx hw).trans (y w hw ((le w).trans lim) inS)
    simp only [flat,zero_add] at bad
    exact bad.not_ge safe
  · rintro ⟨p,y⟩ _ _
    exact ⟨p,fun w h _ _ => y w h⟩

theorem supply_tests (g : Game) :
    (g.UniformTests batches ↔ g.optimum ≤ g.a) ∧
    (g.UniformTests units ↔ g.optimum ≤ g.a) := by
  rw [←factor_iff, history_to_finite]
  exact ⟨budget_iff g _ (fun w => (budget_bounds w).1.trans (budget_bounds w).2),
    budget_iff g _ (fun w => (budget_bounds w).2)⟩

def limited (g : Game) (c : List Step → ℕ) (M : ℕ) : Set ℝ :=
  {r | 1 ≤ r ∧ ∃ f : Policy, ∀ w, g.Valid w → c w ≤ M →
    g.offline g.B w ≤ r * g.online g.B f w}

noncomputable def limitedValue (g : Game) (c : List Step → ℕ) (M : ℕ) :=
  sInf (g.limited c M)

theorem online_nonneg (g : Game) (n : ℕ) (f : Policy) (v : g.Valid w) :
    0 ≤ g.online n f w := by
  induction w generalizing f n with
  | nil => exact le_rfl
  | cons e w ih =>
    cases e with
    | fill => exact ih _ _ v
    | bid p z =>
      rw [online]
      split
      · exact add_nonneg (zero_le_one.trans v.1.1) (ih _ _ v.2)
      · exact ih _ _ v.2

theorem same_game {h : Game} (b : g.B = h.B) (d : g.D = h.D) (w : List Step)
    (n : ℕ) (f : Policy) : (g.Valid w ↔ h.Valid w) ∧
    g.online n f w = h.online n f w ∧ g.offline n w = h.offline n w := by
  induction w generalizing n f with
  | nil => exact ⟨Iff.rfl,rfl,rfl⟩
  | cons e w ih =>
    cases e with
    | fill =>
      rw [Valid,Valid,online,online,offline,offline]
      rw [show g.refill n = h.refill n by simp [refill,b]]
      exact ih _ _
    | bid v z =>
      have p := ih n (after f (.bid v))
      have q := ih (n-1) (after f (.bid v))
      simp [Valid,Price,online,offline,d,p.1,p.2.1,p.2.2,q.2.1,q.2.2]

theorem limit_of_budgets (g : Game) (c : List Step → ℕ) (le : ∀ w, c w ≤ w.length) :
    IsLUB (Set.range (g.limitedValue c)) g.optimum := by
  let h : Game := {g with a := g.optimum, ratio := g.opt_bounds.1}
  obtain ⟨p,b,d,a,w⟩ := g.optimum_isLeast.1
  have ac : h.Achievable :=
    w.stretch b.symm a.le (by change g.D*p.a ≤ p.D*g.optimum; rw [a,d])
  obtain ⟨f,y⟩ := ac
  have feasible (M : ℕ) : g.optimum ∈ g.limited c M :=
    ⟨g.opt_bounds.1,f,by
      intro w v _
      obtain ⟨l,e,q⟩ := same_game (g := g) (h := h) rfl rfl w g.B f
      rw [e,q]
      exact y w (l.mp v)⟩
  have lb (M : ℕ) : 1 ∈ lowerBounds (g.limited c M) := fun _ hw => hw.1
  constructor
  · rintro _ ⟨M,rfl⟩
    exact csInf_le ⟨1,lb M⟩ (feasible M)
  intro x hx
  by_contra! bad
  obtain ⟨t,lo,hi⟩ := exists_between bad
  have gap (M : ℕ) : sInf (g.limited c M) < t := lt_of_le_of_lt (hx ⟨M,rfl⟩) lo
  have one := le_trans (le_csInf ⟨_,feasible 0⟩ (lb 0)) (gap 0).le
  let u : Game := {g with a := t, ratio := one}
  have win : u.Achievable := by
    rw [history_to_finite,←budget_iff u c le]
    intro M _
    obtain ⟨r,⟨_,j,e⟩,z⟩ := exists_lt_of_csInf_lt (s := g.limited c M)
      ⟨_,feasible M⟩ (gap M)
    refine ⟨j,?_⟩
    intro w v m _
    obtain ⟨l,fv,q⟩ := same_game (g := u) (h := g) rfl rfl w u.B j
    rw [q,fv]
    exact (e w (l.mp v) m).trans
      (mul_le_mul_of_nonneg_right z.le (g.online_nonneg _ _ (l.mp v)))
  exact hi.not_ge (g.optimum_isLeast.2 ⟨u,rfl,rfl,rfl,win⟩)

theorem supply_limits (g : Game) :
    IsLUB (Set.range (g.limitedValue batches)) g.optimum ∧
    IsLUB (Set.range (g.limitedValue units)) g.optimum :=
  ⟨g.limit_of_budgets _ (fun w => (budget_bounds w).1.trans (budget_bounds w).2),
   g.limit_of_budgets _ (fun w => (budget_bounds w).2)⟩

end Game
end Admission
