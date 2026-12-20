import Direct.PeakRecords

/-! Cost of merging searches, charging levels, choosing distinct literals and paying for affected copies. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Peak
open Direct.Band
set_option maxHeartbeats 1600000

namespace Markers
variable {V I : Type} [DecidableEq V] [DecidableEq I]

/-- Merge searches at a vertex. Each visited vertex is an entrance
or a child of a branching vertex. Each branching vertex has at most
two children and is obstructed. -/
theorem entrances (visited starts stop branch blocked : Finset V)
    (children : V → Finset V) (cover : visited ⊆ starts ∪ branch.biUnion children)
    (leaves : stop ⊆ visited) (inside : branch ⊆ visited)
    (separate : Disjoint stop branch) (bad : branch ⊆ blocked)
    (binary : ∀ v ∈ branch, (children v).card ≤ 2) :
    stop.card ≤ starts.card + blocked.card := by
  have u := card_le_card (union_subset leaves inside)
  rw [card_union_of_disjoint separate] at u
  have k := (card_le_card cover).trans (card_union_le _ _)
  have d := card_biUnion_le.trans (sum_le_sum binary)
  rw [sum_const,nsmul_eq_mul] at d
  change (branch.biUnion children).card ≤ branch.card * 2 at d
  have n := card_le_card bad
  omega

/-- Weighted form of the entrance recurrence across all levels.
Index zero is the shortest of the levels being counted. -/
theorem layers (A B : ℕ → ℕ) (n : ℕ)
    (step : ∀ i < n, A i ≤ A (i+1) + B i) :
    (∑ i ∈ range n, 2^i*A i) + A 0 ≤
      2^n*A n + 2*(∑ i ∈ range n, 2^i*B i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi => step i (by omega))
    have w := Nat.mul_le_mul_left (2^n) (step n (by omega))
    rw [sum_range_succ,sum_range_succ,pow_succ]
    linarith only [w,h]

theorem bounded (A B : ℕ → ℕ) (n : ℕ)
    (step : ∀ i < n, A i ≤ A (i+1) + B i) (last : A n = 0) :
    (∑ i ∈ range n, 2^i*A i) ≤ 2*(∑ i ∈ range n, 2^i*B i) := by
  have h := layers A B n step
  rw [last,mul_zero,zero_add] at h
  omega

/-- A simultaneous choice of terms can be made avoiding all earlier
footprints, whether or not individual words overlap elsewhere. -/
theorem reserve (A : Finset ℕ) (pins : Finset I) (view : ℕ → Finset I)
    (valid : ℕ → Finset I → Prop)
    (available : ∀ j ∈ A, ∃ S ⊆ view j, valid j S ∧
       Disjoint S (pins ∪ (A.filter fun i => i < j).biUnion view)) :
    ∃ terms : ℕ → Finset I, (∀ j ∈ A, valid j (terms j) ∧ terms j ⊆ view j) ∧
      (A : Set ℕ).PairwiseDisjoint terms ∧ Disjoint (A.biUnion terms) pins := by
  choose! T sub ok d using available
  have earlier (i : ℕ) (a : i ∈ A) (j : ℕ) (b : j ∈ A) (h : i < j) :
      Disjoint (T i) (T j) := by
    apply Disjoint.symm
    apply (d j b).mono_right
    intro x hx
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨a,h⟩,sub i a hx⟩)
  refine ⟨T,fun j m => ⟨ok j m,sub j m⟩,?_,?_⟩
  · intro i a j b ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact earlier i a j b h
    exact (earlier j b i a h).symm
  apply disjoint_left.mpr
  intro x hx p
  obtain ⟨j,m,v⟩ := mem_biUnion.mp hx
  exact disjoint_left.mp (d j m) v (mem_union_left _ p)

/-- A maximal disjoint family of heavy halves pays for the copies
in their doubled parent groups. -/
theorem payment {J : Type} (A : Finset J) (bits : J → Finset I)
    (group : J → Finset V) (P : Finset I) (C : Finset V) (scale : ℕ)
    (charge : ∀ j ∈ A, scale*(group j).card ≤ 2*(bits j).card)
    (distinct : (A : Set J).PairwiseDisjoint bits)
    (paid : ∀ j ∈ A, bits j ⊆ P) (affected : C ⊆ A.biUnion group) :
    scale*C.card ≤ 2*P.card := by
  have sub : A.biUnion bits ⊆ P := by
    intro i hi
    obtain ⟨j,m,h⟩ := mem_biUnion.mp hi
    exact paid j m h
  apply (Nat.mul_le_mul_left scale ((card_le_card affected).trans card_biUnion_le)).trans
  rw [mul_sum]
  apply (sum_le_sum charge).trans
  rw [← mul_sum,← card_biUnion distinct]
  exact Nat.mul_le_mul_left _ (card_le_card sub)

end Markers

end Direct.Peak
