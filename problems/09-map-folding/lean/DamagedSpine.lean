import Std

namespace MapFolding.DamagedSpine

/-- Alternating interval endpoints when each hinge is given in either direction. -/
def Cross (a b c d : Nat) : Prop :=
  (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
  (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)

/-- Within one source gap the set of ports whose mates lie in another
rank interval is contiguous.  This includes mates on either side of the gap. -/
theorem convex_target {l r x y z a b c u v : Nat}
    (sources : l ≤ x ∧ x < y ∧ y < z ∧ z ≤ r)
    (region : v < l ∨ r < u)
    (outer : u ≤ a ∧ a ≤ v ∧ u ≤ c ∧ c ≤ v)
    (middle : b < l ∨ r < b)
    (legalXY : ¬ Cross x a y b) (legalYZ : ¬ Cross y b z c) :
    u ≤ b ∧ b ≤ v := by
  unfold Cross at *
  rcases region with h | h <;> rcases middle with t | t <;> omega

/-- Interleaving four distinct contracted zones would already alternate
the four original endpoints. -/
theorem contraction_preserves_obstruction {zone : Nat → Nat}
    (ordered : ∀ x y, x ≤ y → zone x ≤ zone y) {a b c d : Nat}
    (alternation : zone a < zone c ∧ zone c < zone b ∧ zone b < zone d) :
    Cross a b c d := by
  have reflects : ∀ {x y}, zone x < zone y → x < y := by
    intro x y h
    by_cases h' : y ≤ x
    · have := ordered y x h'
      omega
    · omega
  obtain ⟨h,k,t⟩ := alternation
  have e := reflects h
  have f := reflects k
  have g := reflects t
  unfold Cross
  omega

end MapFolding.DamagedSpine
