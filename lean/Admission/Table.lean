import Admission.Budget

/-! A certificate has only finitely many labelled rows. A label's function
is used at indices 0,...,B only. The successor tests choose a single label
before the comparator's balance is known. -/
namespace Admission
structure Label where
  stock : ℕ
  price : ℝ
  row : Row

abbrev Rows := Finset Label
namespace Game
variable (g : Game)

def Cover (S : Rows) (n : ℕ) (P : Row) : Prop :=
  ∃ u ∈ S, u.stock = n ∧ g.Below u.row P

structure LocalTest (C : ℕ → Row → Prop) (u : Label) : Prop where
  bound : u.stock ≤ g.B
  price : g.Price u.price
  nn : g.Nonneg u.row
  rise : g.Rise u.row
  reject : 1 < u.price → g.Slope u.row u.price
  exhausted : u.stock = 0 → g.Slope u.row g.D
  fill : C (g.refill u.stock) (topup u.row)
  buy : 0 < u.stock → C (u.stock-1) (g.pay u.row u.price)

def sizeBound : ℕ := (g.B+1) * 2^(g.depth+1)

structure Certificate (S : Rows) : Prop where
  start : g.Cover S g.B (flat 0)
  valid : ∀ u ∈ S, g.LocalTest (g.Cover S) u

def Certified : Prop := ∃ S : Rows, S.card ≤ g.sizeBound ∧ g.Certificate S

/-- During construction an edge can also be left at a restart row. -/
def Link (S : Rows) (n : ℕ) (P : Row) : Prop :=
  g.Cover S n P ∨ (n ≤ g.B ∧ g.Below (g.anchor n) P)
def PartialTable (S : Rows) : Prop := ∀ u ∈ S, g.LocalTest (g.Link S) u
def Tree (d n : ℕ) (P : Row) : Prop :=
  ∃ S, S.card < 2^d ∧ g.PartialTable S ∧ g.Link S n P
def Expanded (d n : ℕ) (P : Row) : Prop :=
  ∃ S, S.card < 2^d ∧ g.PartialTable S ∧ g.Cover S n P

variable {g} {S T : Rows} {P Q : Row} {t : ℝ} {d n : ℕ}
theorem Cover.lift (h : g.Cover S n P) (e : S ⊆ T) (b : g.Below P Q) : g.Cover T n Q := by
  obtain ⟨u,us,k,v⟩ := h
  exact ⟨u,e us,k,v.trans b⟩

theorem Link.lift (h : g.Link S n P) (e : S ⊆ T) : g.Link T n P :=
  h.imp (fun v => v.lift e (fun _ _ => le_rfl)) id

theorem LocalTest.map {C D : ℕ → Row → Prop} {u : Label} (v : g.LocalTest C u)
    (f : ∀ i R, C i R → D i R) : g.LocalTest D u :=
  ⟨v.bound,v.price,v.nn,v.rise,v.reject,v.exhausted,f _ _ v.fill,fun h => f _ _ (v.buy h)⟩

theorem Normal.join (m : g.Normal n P t Q) (b : n ≤ g.B)
    (f : g.Tree d (g.refill n) (topup Q))
    (a : 0 < n → g.Tree d (n-1) (g.pay Q t)) : g.Expanded (d+1) n P := by
  classical
  obtain ⟨S,cs,vs,fs⟩ := f
  have ex : ∃ T : Rows, T.card < 2^d ∧ g.PartialTable T ∧
      (0 < n → g.Link T (n-1) (g.pay Q t)) := by
    by_cases e : 0 < n
    · obtain ⟨T,ct,vt,at'⟩ := a e
      exact ⟨T,ct,vt,fun _ => at'⟩
    exact ⟨∅,by simp,by intro u h; simp at h,fun h => False.elim (e h)⟩
  obtain ⟨T,ct,vt,at'⟩ := ex
  let u : Label := ⟨n,t,Q⟩
  let U := insert u (S ∪ T)
  have ls : S ⊆ U := fun _ e => Finset.mem_insert_of_mem (Finset.mem_union_left _ e)
  have lt : T ⊆ U := fun _ e => Finset.mem_insert_of_mem (Finset.mem_union_right _ e)
  refine ⟨U,?_,?_,u,Finset.mem_insert_self _ _,rfl,m.smaller⟩
  · have z := Finset.card_insert_le u (S ∪ T)
    have v := Finset.card_union_le S T
    unfold U
    rw [pow_succ]
    omega
  · intro y hy
    obtain rfl | h := Finset.mem_insert.mp hy
    · exact ⟨b,m.price,m.live.nn,m.rise,m.floor,m.closed,fs.lift ls,fun h => (at' h).lift lt⟩
    rcases Finset.mem_union.mp h with v | v
    · exact (vs _ v).map (fun _ _ q => q.lift ls)
    · exact (vt _ v).map (fun _ _ q => q.lift lt)

theorem Expanded.tree (e : g.Expanded d n P) : g.Tree d n P := by
  obtain ⟨S,a,b,c⟩ := e
  exact ⟨S,a,b,.inl c⟩

theorem Funded.tree (z : g.Funded n P d) (w : g.Root)
    (b : n ≤ g.B) (v : g.Live n P) (r : g.Rise P) : g.Tree d n P := by
  induction d using Nat.strong_induction_on generalizing n P with
  | h d ih =>
    by_cases c : g.Below (g.anchor n) P
    · exact ⟨∅,by simp,by intro y hy; simp at hy,.inr ⟨b,c⟩⟩
    obtain ⟨t,Q,m⟩ := v.normalize r
    have p := z.advance w b v r c m
    have lt : d-1 < d := by have := p.1; omega
    have fill := ih _ lt p.2.1 (min_le_left _ _) m.live.fill m.rise.topup
    have take (hn : 0 < n) := ih _ lt p.2.2 (by omega) (m.accepted hn) (m.rise.skip.plus _)
    have j := (m.join b fill take).tree
    rwa [show d-1+1=d by omega] at j

end Game
end Admission
