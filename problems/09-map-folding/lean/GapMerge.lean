import Std

namespace MapFolding.GapMerge

/-- Each chain embeds in the merged order. The two images occupy all positions. -/
structure Shuffle (p q : Nat) where
  left : Fin p → Fin (p + q)
  right : Fin q → Fin (p + q)
  leftIncreasing : ∀ {i j}, i.val < j.val → (left i).val < (left j).val
  rightIncreasing : ∀ {i j}, i.val < j.val → (right i).val < (right j).val
  disjoint : ∀ i j, left i ≠ right j
  covers : ∀ k, (∃ i, left i = k) ∨ ∃ j, right j = k

private theorem no_between {f : Fin p → Fin m}
    (inc : ∀ {i j}, i.val < j.val → (f i).val < (f j).val)
    {lo hi : Fin p} (consecutive : lo.val + 1 = hi.val) (k : Fin p) :
    ¬ ((f lo).val < (f k).val ∧ (f k).val < (f hi).val) := by
  rintro ⟨above, below⟩
  have first : lo.val < k.val := by
    by_cases h : k.val = lo.val
    · have he : k = lo := Fin.ext h
      rw [he] at above
      omega
    · by_cases h' : k.val < lo.val
      · have := inc h'
        omega
      · omega
  have last : k.val < hi.val := by
    by_cases h : k.val = hi.val
    · have he : k = hi := Fin.ext h
      rw [he] at below
      omega
    · by_cases h' : hi.val < k.val
      · have := inc h'
        omega
      · omega
  omega

/-- Consecutive hinge endpoints within each chain alternate if their two
middle endpoints occur as an immediate change of chain with both hinges open.

At the lattice state between the two adjacent steps, the last members
placed from the left and right chains are exactly the two lower endpoints.
The next steps of those chains place the upper endpoints. Thus for incoming
right and outgoing left the turn lies at `(i.val + 1, j.val + 1)`, and the
same state applies to incoming left and outgoing right. -/
theorem alternates_iff_turn (s : Shuffle p q)
    {i iNext : Fin p} {j jNext : Fin q}
    (leftStep : i.val + 1 = iNext.val) (rightStep : j.val + 1 = jNext.val) :
    let a := (s.left i).val
    let b := (s.left iNext).val
    let c := (s.right j).val
    let d := (s.right jNext).val
    ((a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)) ↔
    ((a < c ∧ c + 1 = b ∧ b < d) ∨ (c < a ∧ a + 1 = d ∧ d < b)) := by
  dsimp
  constructor
  · rintro (⟨ac, cb, bd⟩ | ⟨ca, ad, db⟩)
    · refine Or.inl ⟨ac, ?_, bd⟩
      by_cases notAdjacent : (s.right j).val + 1 ≠ (s.left iNext).val
      · have gap : (s.right j).val + 1 < (s.left iNext).val := by omega
        let k : Fin (p+q) := ⟨(s.right j).val + 1, Nat.lt_trans gap (s.left iNext).isLt⟩
        rcases s.covers k with ⟨t, ht⟩ | ⟨t, ht⟩
        · have eq : (s.left t).val = (s.right j).val + 1 := congrArg Fin.val ht
          exact False.elim (no_between s.leftIncreasing leftStep t ⟨by omega, by omega⟩)
        · have eq : (s.right t).val = (s.right j).val + 1 := congrArg Fin.val ht
          exact False.elim (no_between s.rightIncreasing rightStep t ⟨by omega, by omega⟩)
      · omega
    · refine Or.inr ⟨ca, ?_, db⟩
      by_cases notAdjacent : (s.left i).val + 1 ≠ (s.right jNext).val
      · have gap : (s.left i).val + 1 < (s.right jNext).val := by omega
        let k : Fin (p+q) := ⟨(s.left i).val + 1, Nat.lt_trans gap (s.right jNext).isLt⟩
        rcases s.covers k with ⟨t, ht⟩ | ⟨t, ht⟩
        · have eq : (s.left t).val = (s.left i).val + 1 := congrArg Fin.val ht
          exact False.elim (no_between s.leftIncreasing leftStep t ⟨by omega, by omega⟩)
        · have eq : (s.right t).val = (s.left i).val + 1 := congrArg Fin.val ht
          exact False.elim (no_between s.rightIncreasing rightStep t ⟨by omega, by omega⟩)
      · omega
  · rintro (⟨ac, adjacency, bd⟩ | ⟨ca, adjacency, db⟩)
    · exact Or.inl ⟨ac, by omega, bd⟩
    · exact Or.inr ⟨ca, by omega, db⟩

end MapFolding.GapMerge
