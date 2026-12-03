import Std

/-! Independent adjacent exchanges in a fixed topological order. -/

namespace MapFolding.GapRuns

/-- A mask marks the lower positions of disjoint adjacent pairs. -/
def Separated (mask : Nat → Bool) : Prop :=
  ∀ i, mask i = true → mask (i + 1) = false

def swapRank (mask : Nat → Bool) (i : Nat) : Nat :=
  if mask i then i + 1
  else if 0 < i ∧ mask (i - 1) = true then i - 1
  else i

theorem swap_involutive {mask : Nat → Bool} (sep : Separated mask) (i : Nat) :
    swapRank mask (swapRank mask i) = i := by
  by_cases lead : mask i = true
  · have next := sep i lead
    simp [swapRank, lead, next]
  · by_cases trail : 0 < i ∧ mask (i - 1) = true
    · have h : i - 1 + 1 = i := by omega
      simp [swapRank, lead, trail, trail.2, h]
    · simp [swapRank, lead, trail]

/-- The only reversal is the pair at the selected start itself. -/
theorem swap_preserves {mask : Nat → Bool} (sep : Separated mask) {a b : Nat}
    (ab : a < b) (untouched : b ≠ a + 1 ∨ mask a = false) :
    swapRank mask a < swapRank mask b := by
  by_cases aLead : mask a = true
  · have na : b ≠ a + 1 := by
      rcases untouched with notNext | falseA
      · exact notNext
      · simp [aLead] at falseA
    by_cases bTrail : 0 < b ∧ mask (b - 1) = true
    · have n₂ : b ≠ a + 2 := by
        intro eq
        have falseNext := sep a aLead
        have h : b - 1 = a + 1 := by omega
        rw [h, falseNext] at bTrail
        simp at bTrail
      unfold swapRank
      rw [if_pos aLead]
      split <;> simp [bTrail] <;> omega
    · unfold swapRank
      rw [if_pos aLead]
      split <;> simp [bTrail] <;> omega
  · by_cases bTrail : 0 < b ∧ mask (b - 1) = true
    · have nb : b ≠ a + 1 := by
        intro eq
        have h : b - 1 = a := by omega
        exact aLead (h ▸ bTrail.2)
      by_cases bLead : mask b = true <;> by_cases aTrail : 0 < a ∧ mask (a - 1) = true <;>
        simp [swapRank, aLead, bLead, aTrail, bTrail] <;> omega
    · by_cases bLead : mask b = true <;> by_cases aTrail : 0 < a ∧ mask (a - 1) = true <;>
        simp [swapRank, aLead, bLead, aTrail, bTrail] <;> omega

theorem reads_mask {mask : Nat → Bool} (sep : Separated mask) (i : Nat) :
    swapRank mask i < swapRank mask (i + 1) ↔ mask i = false := by
  cases hm : mask i with
  | false => simp [hm, swap_preserves sep (Nat.lt_succ_self i) (Or.inr hm)]
  | true =>
    have next := sep i hm
    simp [swapRank, hm, next]

/-- The natural positions start in topological order. A mask may select
only adjacent positions with no required relation in that order. -/
theorem swap_extends {required : Nat → Nat → Prop} {mask : Nat → Bool}
    (topological : ∀ a b, required a b → a < b)
    (sep : Separated mask)
    (incomparable : ∀ i, mask i = true → ¬ required i (i + 1)) :
    ∀ a b, required a b → swapRank mask a < swapRank mask b := by
  intro a b hab
  apply swap_preserves sep (topological _ _ hab)
  by_cases h : b = a + 1
  · subst b
    exact Or.inr (Bool.eq_false_iff.mpr fun hm => incomparable a hm hab)
  · exact Or.inl h

/-- Two sets of disjoint exchanges give the same order only if the masks agree. -/
theorem distinct_masks {m₁ m₂ : Nat → Bool} (s₁ : Separated m₁) (s₂ : Separated m₂)
    (same : ∀ a b, (swapRank m₁ a < swapRank m₁ b) ↔
      (swapRank m₂ a < swapRank m₂ b)) : m₁ = m₂ := by
  funext i
  have h := same i (i + 1)
  rw [reads_mask s₁, reads_mask s₂] at h
  cases v : m₁ i <;> cases w : m₂ i <;> simp_all

end MapFolding.GapRuns
