import Admission.Equivalence

/-! General finite devices, including transitions on rejected bids.
    The stock is a function of the state. No threshold assumption. -/
noncomputable section
namespace Admission
structure Device (σ : Type) where
  start : σ
  stock : σ → ℕ
  act : σ → ℝ → Bool
  step : σ → Event → σ

namespace Device
variable {σ : Type} (M : Device σ)

def locate (M : Device σ) (s : σ) : List Event → σ
  | [] => s
  | e :: h => M.step (M.locate s h) e

def policy (s : σ) : Policy := fun h p => M.act (M.locate s h) p

theorem locate_extend (s : σ) (h : List Event) (e : Event) :
    M.locate s (h ++ [e]) = M.locate (M.step s e) h := by
  induction h with
  | nil => rfl
  | cons u h ih => simp only [List.cons_append, locate, ih]

theorem residual (s : σ) (e : Event) : after (M.policy s) e = M.policy (M.step s e) := by
  funext h p
  simp only [after,policy,locate_extend]

end Device

namespace Machine
variable {σ : Type} (M : Machine σ)
def device : Device σ := ⟨M.start,M.stock,M.take,M.go⟩
theorem device_rule (s : σ) : M.device.policy s = M.policy s := by
  have e (h : List Event) : M.device.locate s h = M.locate s h := by
    induction h with
    | nil => rfl
    | cons _ _ ih => rw [Device.locate, locate, ih]; rfl
  funext h p
  rw [Device.policy,e]
  rfl
end Machine

namespace Game
variable {σ : Type} {g : Game} {M : Device σ}

structure Lawful (g : Game) (M : Device σ) : Prop where
  init : M.stock M.start = g.B
  bounded : ∀ s, M.stock s ≤ g.B
  fill : ∀ s, M.stock (M.step s .fill) = g.refill (M.stock s)
  bid : ∀ s p, g.Price p → M.stock (M.step s (.bid p)) =
    if M.act s p = true ∧ 0 < M.stock s then M.stock s - 1 else M.stock s

theorem Physical.lawful {T : Machine σ} (w : g.Physical T) : g.Lawful T.device := by
  refine ⟨w.start,w.cap,w.fill,?_⟩
  intro s p _
  simp only [Machine.device,Machine.go]
  by_cases e : T.take s p = true
  · have u := ((T.now s p).mp e).1
    simp [e,u,w.buy s u]
  · simp [e]

variable (g M)
def charge (s : σ) (x : ℕ) : Set ℝ :=
  {z | ∃ w : List Step, g.Valid w ∧
    z = g.offline x w - g.a*g.online (M.stock s) (M.policy s) w}

def future (s : σ) : Row := fun x => sSup (g.charge M s x)
def BoundedAt (s : σ) : Prop := ∃ P, g.Bounds (M.stock s) P (M.policy s)
def Least (s : σ) : Prop :=
  g.BoundedAt M s ∧ ∀ i, M.stock i = M.stock s →
    g.Bounds (M.stock i) (g.future M s) (M.policy i) →
    g.Below (g.future M s) (g.future M i)

variable {g M} {s i : σ} {P : Row}

theorem charge_ne (g : Game) (M : Device σ) (s : σ) (x : ℕ) :
    (g.charge M s x).Nonempty := ⟨_,[],trivial,rfl⟩

theorem future_le (h : g.Bounds (M.stock s) P (M.policy s)) :
    g.Below (g.future M s) P := by
  intro x hx
  apply csSup_le (charge_ne _ _ _ _)
  rintro _ ⟨w,hw,rfl⟩
  linarith [h x hx w hw]

theorem BoundedAt.bounds (z : g.BoundedAt M s) :
    g.Bounds (M.stock s) (g.future M s) (M.policy s) := by
  obtain ⟨P,h⟩ := z
  intro x hx w hw
  have bd : BddAbove (g.charge M s x) := by
    refine ⟨P x,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    linarith [h x hx v hv]
  exact sub_le_iff_le_add.mp (le_csSup bd ⟨w,hw,rfl⟩)

theorem BoundedAt.rise (z : g.BoundedAt M s) : g.Rise (g.future M s) := by
  intro x hx
  apply csSup_le (charge_ne _ _ _ _)
  rintro _ ⟨w,hw,rfl⟩
  linarith [g.offline_mono (x := x) (y := x+1) (by omega) hw, z.bounds _ hx w hw]

theorem Least.bounds (z : g.Least M s) :
    g.Bounds (M.stock s) (g.future M s) (M.policy s) := z.1.bounds
theorem Least.last (z : g.Least M s) : g.cost (M.stock s) ≤ g.future M s g.B :=
  z.bounds.live.last z.1.rise

theorem select_least [Fintype σ] {n : ℕ} (e : M.stock i = n)
    (h : g.Bounds n P (M.policy i)) :
    ∃ s, M.stock s = n ∧ g.Least M s ∧ g.Below (g.future M s) P := by
  classical
  let A := Finset.univ.filter (fun x => M.stock x = n ∧ g.Bounds n P (M.policy x))
  have ne : A.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,h⟩⟩
  let I := Finset.range (g.B+1)
  obtain ⟨s,hs,good⟩ := A.exists_min_image (fun v => ∑ x ∈ I, g.future M v x) ne
  obtain ⟨es,bs⟩ := (Finset.mem_filter.mp hs).2
  have atS : g.Bounds (M.stock s) P (M.policy s) := es.symm ▸ bs
  have upper := future_le atS
  refine ⟨s,es,⟨⟨_,atS⟩,?_⟩,upper⟩
  intro j ej bj x hx
  have z : j ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,ej.trans es,?_⟩
    rw [← es,←ej]
    exact fun y hy v hv => (bj y hy v hv).trans (add_le_add_left (upper y hy) _)
  by_contra! bad
  have lower := future_le bj
  have strict : ∑ y ∈ I, g.future M j y < ∑ y ∈ I, g.future M s y := by
    apply Finset.sum_lt_sum
    · intro y hy
      exact lower y (Nat.le_of_lt_succ (Finset.mem_range.mp hy))
    · exact ⟨x,Finset.mem_range.mpr (Nat.lt_succ_of_le hx),bad⟩
  exact strict.not_ge (good j z)

end Game
end Admission
