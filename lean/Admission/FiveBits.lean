import Admission.FiveForced

/-! The smallest number of mutable bits at the five-unit endpoint.
    Counts stock as part of the state and permits arbitrary price tests. -/
namespace Admission.Game
open Finset
variable {σ : Type} [Fintype σ] {M : Device σ}

namespace Five
def tags : Finset (ℕ × ℕ) :=
  {(5,70577),(4,70577),(3,141154),(3,70577),(2,282308),(2,108580),
   (1,542900),(0,1046900),(1,209380),(2,93700),(1,325060),(2,121460),
   (1,412980),(2,139940),(1,482420),(2,148900)}

noncomputable def tag (M : Device σ) (s : σ) : ℕ × ℕ :=
  (M.stock s, ⌊fee M s⌋₊)

theorem appears {n v : ℕ} (h : Has M n v) : (n,v) ∈ univ.image (tag M) := by
  obtain ⟨s,p,q⟩ := h
  exact mem_image.mpr ⟨s,mem_univ _,by simp only [tag,p.stock,q,Nat.floor_natCast]⟩

theorem smaller (sp : Split M) : (univ.image (tag M)).card < Fintype.card σ := by
  obtain ⟨i,j,p,q,u,v,d⟩ := sp
  rw [←card_univ]
  apply lt_of_le_of_ne card_image_le
  intro e
  have x : tag M i = tag M j := by simp only [tag,p.stock,q.stock,u,v]
  exact d (card_image_iff.mp e (mem_univ i) (mem_univ j) x)

theorem coverage (w : five.Lawful M) (v : five.Competitive (M.policy M.start)) :
    tags ⊆ univ.image (tag M) ∧ Split M := by
  obtain ⟨a,b,c,d,e,f,sp,x,h,z⟩ := initial w v
  have g : Has M 3 70577 := by
    obtain ⟨i,_,m,_,price,_,_⟩ := sp
    exact ⟨i,m,price⟩
  have k : Has M 0 1046900 := ⟨x,h,h.empty⟩
  obtain ⟨p1,q1,p2,q2,p3,q3,p4,q4⟩ := turnover w h z
  refine ⟨?_,sp⟩
  simp only [tags,insert_subset_iff,singleton_subset_iff]
  repeat' first | constructor | apply appears; norm_num; assumption

end Five

theorem five_states (w : five.Lawful M) (v : five.Competitive (M.policy M.start)) :
    17 ≤ Fintype.card σ := by
  obtain ⟨h,sp⟩ := Five.coverage w v
  have r := lt_of_le_of_lt (card_le_card h) (Five.smaller sp)
  rwa [show Five.tags.card = 16 by decide] at r

def Fits (g : Game) (k : ℕ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (M : Device σ), Fintype.card σ ≤ 2^k ∧
    g.Lawful M ∧ g.Competitive (M.policy M.start)

theorem five_device : five.Lawful (fiveTable.engine 70577).device ∧
    five.Competitive ((fiveTable.engine 70577).device.policy fiveTable.start) := by
  have t := Chart.sound fiveTable_valid (by decide) (by decide) five rfl
    (by norm_num [five,fiveSpan]) (by norm_num [five])
  rw [Machine.device_rule]
  exact ⟨t.physical.lawful,five_witness⟩

theorem five_bits (k : ℕ) : five.Fits k ↔ 5 ≤ k := by
  constructor
  · rintro ⟨σ,_,M,b,w,v⟩
    have l := (five_states w v).trans b
    by_contra! fail
    have f : (2:ℕ)^k ≤ 2^4 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro h
    refine ⟨Fin 22,inferInstance,(fiveTable.engine 70577).device,?_,five_device⟩
    rw [Fintype.card_fin]
    exact le_trans (show 22 ≤ 2^5 by decide) (Nat.pow_le_pow_right (by decide) h)

end Admission.Game
