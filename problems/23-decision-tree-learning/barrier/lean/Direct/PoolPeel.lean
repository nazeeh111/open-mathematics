import Direct.PoolMark

/-! Peel small prescribed sets while protecting a fixed set of physical coordinates. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Storage
set_option maxHeartbeats 1900000

variable {I J : Type} [DecidableEq I] [DecidableEq J]
  {d N : ℕ} {L A : Finset J} {R : J → Finset I} {Z : Finset I}

omit [DecidableEq J] in
theorem cost_in (A : Finset J) (R : J → Finset I) (Z : Finset I) :
    ∑ i ∈ Z, (A.filter (fun j => i ∈ R j)).card =
      ∑ j ∈ A, (R j ∩ Z).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [← card_filter]
  congr 1
  ext i
  simp [and_comm]

omit [DecidableEq J] in
theorem blocked (cheap : ∀ j ∈ A, 4*(R j ∩ Z).card < d) :
    4*((A.biUnion R) ∩ Z).card ≤ d*A.card := by
  have sub : A.biUnion R ∩ Z ⊆ A.biUnion (fun j => R j ∩ Z) := by
    intro i hi
    obtain ⟨a,z⟩ := mem_inter.mp hi
    obtain ⟨j,hj,r⟩ := mem_biUnion.mp a
    exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨r,z⟩⟩
  calc
    _ ≤ 4*∑ j ∈ A, (R j ∩ Z).card :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ j ∈ A, 4*(R j ∩ Z).card := mul_sum _ _ _
    _ ≤ ∑ _j ∈ A, d := sum_le_sum fun j hj => (cheap j hj).le
    _ = _ := by simp [Nat.mul_comm]

/-- Some requested row has an unlocked coordinate that occurs in no
other requested row. No bound is required on the other logical outputs. -/
theorem pivot (layout : Layout d N R L) (sub : A ⊆ L) (many : A.card ≤ N)
    (ne : A.Nonempty) (cheap : ∀ j ∈ A, 4*(R j ∩ Z).card < d) :
    ∃ j ∈ A, ∃ i ∈ R j, i ∉ Z ∧ ∀ k ∈ A.erase j, i ∉ R k := by
  let V := A.biUnion R \ Z
  by_contra none
  have twice : ∀ i ∈ V, 2 ≤ (A.filter (fun j => i ∈ R j)).card := by
    intro i hi
    obtain ⟨used,off⟩ := mem_sdiff.mp hi
    obtain ⟨j,hj,r⟩ := mem_biUnion.mp used
    by_contra! low
    have one : (A.filter (fun j => i ∈ R j)).card ≤ 1 := by omega
    apply none
    refine ⟨j,hj,i,r,off,?_⟩
    intro k hk h
    obtain ⟨nj,ka⟩ := mem_erase.mp hk
    exact nj (card_le_one.mp one _ (mem_filter.mpr ⟨ka,h⟩) _ (mem_filter.mpr ⟨hj,r⟩))
  have bound : 2*V.card ≤ d*A.card := by
    calc
      _ = ∑ _i ∈ V, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ V, (A.filter (fun j => i ∈ R j)).card := sum_le_sum twice
      _ = ∑ j ∈ A, (R j ∩ V).card := cost_in A R V
      _ ≤ ∑ _j ∈ A, d := sum_le_sum fun j hj =>
        (card_le_card inter_subset_left).trans (layout.width _ (sub hj))
      _ = _ := by simp [Nat.mul_comm]
  have high := layout.covers A sub many
  have pay := blocked cheap
  have positive := Nat.mul_pos layout.pos (card_pos.mpr ne)
  have parts := card_sdiff_add_card_inter (A.biUnion R) Z
  unfold V at bound
  omega

end Direct.Storage
