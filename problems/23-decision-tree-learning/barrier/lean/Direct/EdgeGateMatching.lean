import Direct.TollOuter

/-! Prepaying tests with a partial matching on copies of the vertex cover. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

variable {I : Type} [DecidableEq I]

/-- R i are the distinct neighbors reserved for copies of i.
N i lists only neighbors on the independent side. -/
structure Packing (C S : Finset I) (N R : I → Finset I) (K : I → ℕ) : Prop where
  early : S ⊆ C
  part : ∀ i ∈ C, R i ⊆ N i
  apart : (C : Set I).PairwiseDisjoint R
  capacity : ∀ i ∈ C, (R i).card ≤ K i
  covered : ∀ i ∈ S, (R i).card = K i
  full : ∀ i ∈ C \ S, N i ⊆ C.biUnion R

variable {C S P : Finset I} {N R : I → Finset I} {K : I → ℕ}

theorem Packing.core (m : Packing C S N R K) :
    ((C \ S).biUnion N).card ≤ ∑ i ∈ C, K i := by
  refine (card_le_card (biUnion_subset.mpr m.full)).trans ?_
  exact card_biUnion_le.trans (sum_le_sum m.capacity)

/-- Any set of tests meeting all edges pays for each skipped early
test by using the extra unit at its distinct reserved neighbors. -/
theorem Packing.skip (m : Packing C S N R K)
    (cover : ∀ i ∈ C, ∀ j ∈ N i, i ∈ P ∨ j ∈ P) :
    ∑ i ∈ S \ P, K i ≤ P.card := by
  have h : S \ P ⊆ C := sdiff_subset.trans m.early
  have d : ((S \ P : Finset I) : Set I).PairwiseDisjoint R :=
    fun _ a _ b n => m.apart (h a) (h b) n
  have u : (S \ P).biUnion R ⊆ P := by
    refine biUnion_subset.mpr (fun i hi j hj => ?_)
    exact (cover i (h hi) j (m.part i (h hi) hj)).resolve_left (mem_sdiff.mp hi).2
  have r := card_le_card u
  rw [card_biUnion d] at r
  exact le_trans (le_of_eq (sum_congr rfl fun i hi =>
    (m.covered i (mem_sdiff.mp hi).1).symm)) r

theorem Packing.fee (m : Packing C S N R K)
    (cover : ∀ i ∈ C, ∀ j ∈ N i, i ∈ P ∨ j ∈ P) :
    ∑ i ∈ P ∪ S, K i ≤ ∑ i ∈ P, (K i + 1) := by
  rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff,
      sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  exact Nat.add_le_add_left (m.skip cover) _

end Direct.GraphGate
