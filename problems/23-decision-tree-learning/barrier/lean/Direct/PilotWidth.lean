import Direct.PilotBranch

/-! A bounded branching set, away from controls already fixed. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {S U : Finset I} {A B : I → Finset I}

theorem outside (z : I → Bool) (p : ∀ i ∈ S, ∀ j ∈ A i, j ∈ U → z j = true)
    (n : ∀ i ∈ S, ∀ j ∈ B i, j ∈ U → z j = false) :
    Disjoint U (conflicts S A B) := by
  apply disjoint_left.mpr
  intro j h e
  obtain ⟨a,b⟩ := mem_inter.mp e
  obtain ⟨i,hi,r⟩ := mem_biUnion.mp a
  obtain ⟨k,hk,t⟩ := mem_biUnion.mp b
  have x := p i hi j r h
  rw [n k hk j t h] at x
  contradiction

theorem width {k : ℕ} (d : Disjoint U (conflicts S A B))
    (small : ∀ i ∈ S, (A i \ U).card ≤ k) :
    (conflicts S A B).card ≤ S.card*k := by
  have sub : conflicts S A B ⊆ S.biUnion (fun i => A i \ U) := by
    intro j hj
    have u : j ∉ U := fun m => disjoint_left.mp d m hj
    obtain ⟨i,hi,v⟩ := mem_biUnion.mp (mem_inter.mp hj).1
    exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨v,u⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ i ∈ S, (A i \ U).card := card_biUnion_le
    _ ≤ ∑ _i ∈ S, k := sum_le_sum small
    _ = _ := by simp

theorem six (h : S.card = 3) (d : Disjoint U (conflicts S A B))
    (small : ∀ i ∈ S, (A i \ U).card ≤ 2) :
    (conflicts S A B).card ≤ 6 := by
  simpa only [h] using width d small

end Direct.Pilot
