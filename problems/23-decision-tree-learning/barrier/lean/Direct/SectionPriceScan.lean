import Direct.SectionPrice

/-!
# Enumerating the support list without constructing the powerset

Process the blocks one at a time. Every current candidate can be kept as
it is or extended by the new block if its width fits. Count each attempted
extension, including rejected ones. At every stage the partial list is a
subset of the final list.
-/

open Finset
namespace Direct.Section.Price

variable {ι : Type*} [DecidableEq ι] {i : ι} {J : Finset ι}

/-- Test one extension of each current candidate. -/
def extend (width : ι → ℕ) (b : ℕ) (i : ι) (U : Finset (Finset ι)) :=
  U ∪ ((U.filter fun S => width i + (∑ j ∈ S, width j) ≤ b).image (insert i))

theorem extend_small (hi : i ∉ J) (width : ι → ℕ) (b : ℕ) :
    extend width b i (small J width b) = small (insert i J) width b := by
  ext S
  rw [extend, mem_union, mem_image, mem_small, mem_small]
  constructor
  · rintro (⟨sub, fit⟩ | ⟨T, hT, rfl⟩)
    · exact ⟨sub.trans (subset_insert _ _), fit⟩
    obtain ⟨prev, fit⟩ := mem_filter.mp hT
    have sub := (mem_small.mp prev).1
    refine ⟨insert_subset_insert i sub, ?_⟩
    rw [sum_insert (fun h => hi (sub h))]
    exact fit
  rintro ⟨sub, fit⟩
  by_cases hs : i ∈ S
  · have ss : S.erase i ⊆ J := by
      intro j hj
      obtain ⟨ne, mem⟩ := mem_erase.mp hj
      exact (mem_insert.mp (sub mem)).resolve_left ne
    have prev : (∑ j ∈ S.erase i, width j) ≤ b :=
      (sum_le_sum_of_subset (erase_subset _ _)).trans fit
    right
    refine ⟨S.erase i, mem_filter.mpr ⟨mem_small.mpr ⟨ss, prev⟩, ?_⟩, insert_erase hs⟩
    rw [add_sum_erase _ _ hs]
    exact fit
  left
  refine ⟨?_, fit⟩
  intro j hj
  exact (mem_insert.mp (sub hj)).resolve_left fun e => hs (e ▸ hj)

/-- A fold computing both the support list and the number of attempted extensions. -/
def scan (width : ι → ℕ) (b : ℕ) (order : List ι) : Finset (Finset ι) × ℕ :=
  order.foldr (fun i state =>
    (extend width b i state.1, state.2 + state.1.card)) ({∅}, 0)

theorem scan_spec (width : ι → ℕ) (b : ℕ) {order : List ι} (fresh : order.Nodup) :
    (scan width b order).1 = small order.toFinset width b ∧
      (scan width b order).2 ≤ order.length * (scan width b order).1.card := by
  induction order with
  | nil =>
    refine ⟨?_, Nat.zero_le _⟩
    ext S
    simp [scan, mem_small]
    rintro rfl
    simp
  | cons i tail ih =>
    obtain ⟨hi, rest⟩ := List.nodup_cons.mp fresh
    obtain ⟨eq, work⟩ := ih rest
    let U := (scan width b tail).1
    change extend width b i U = _ ∧
      (scan width b tail).2 + U.card ≤ (i :: tail).length * (extend width b i U).card
    constructor
    · rw [List.toFinset_cons, ← extend_small (by simpa using hi : i ∉ tail.toFinset)]
      exact congrArg (extend width b i) eq
    have incl : U ⊆ extend width b i U := subset_union_left
    calc
      _ ≤ tail.length * U.card + U.card := Nat.add_le_add_right work _
      _ = (i :: tail).length * U.card := by rw [List.length_cons, Nat.succ_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card incl)

theorem scan_bound {X : Type*} [DecidableEq X] [Fintype X] {E : Finset (X → Bool)}
    {order : List (Finset X)} (fresh : order.Nodup)
    (disj : (order.toFinset : Set (Finset X)).PairwiseDisjoint id)
    (miss : ∀ C ∈ order.toFinset, ∃ u, u ∉ projection E C)
    {p q : ℕ} (dense : p * 2 ^ Fintype.card X ≤ q * E.card) (b : ℕ) :
    (scan card b order).2 * p ≤ order.length * (2 ^ b * q) := by
  obtain ⟨eq, cost⟩ := scan_spec card b fresh
  rw [eq] at cost
  apply (Nat.mul_le_mul_right p cost).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (small_bound disj miss dense b)

end Direct.Section.Price
