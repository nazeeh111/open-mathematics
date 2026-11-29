import Std

namespace MapFolding.UniversalOrder

/-- The layer of a stamp is the upper lane adjacent to its corridor step. -/
def lane (height : Nat → Int) (i : Nat) : Int :=
  max (height i) (height (i+1))

/-- Order by lane, and read consecutive lanes in opposite physical directions. -/
def Below (height : Nat → Int) (a b : Nat) : Prop :=
  lane height a < lane height b ∨
    (lane height a = lane height b ∧
      ((lane height a % 2 = 0 ∧ a < b) ∨ (lane height a % 2 = 1 ∧ b < a)))

/-- The lane comparison defines a strict total order on physical stamps. -/
theorem below_strict_total_order (height : Nat → Int) :
    (∀ a, ¬ Below height a a) ∧
    (∀ a b c, Below height a b → Below height b c → Below height a c) ∧
    (∀ a b, a ≠ b → Below height a b ∨ Below height b a) := by
  unfold Below
  refine ⟨?_, ?_, ?_⟩
  · intro a
    omega
  · intro a b c ab bc
    omega
  · intro a b distinct
    omega

private theorem lane_le_of_below (h : Below height i j) :
    lane height i ≤ lane height j := by
  unfold Below at h
  omega

private theorem parity (height : Nat → Int)
    (unit : ∀ i, height (i+1) = height i + 1 ∨ height (i+1) = height i - 1)
    (i : Nat) : height i % 2 = (height 0 + (i : Int)) % 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have next := unit i
    push_cast
    omega

private theorem corridor_bounds (height : Nat → Int)
    (unit : ∀ i, height (i+1) = height i + 1 ∨ height (i+1) = height i - 1)
    {i a b : Nat} (ends : (a = i ∧ b = i+1) ∨ (a = i+1 ∧ b = i)) :
    (height (i+1) ≤ lane height a ∧ lane height a ≤ height (i+1)+1) ∧
    (height (i+1) ≤ lane height b ∧ lane height b ≤ height (i+1)+1) := by
  have before := unit i
  have after := unit (i+1)
  rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold lane <;> omega

private theorem bounce_cannot_split (height : Nat → Int)
    {i a b x : Nat} (ends : (a = i ∧ b = i+1) ∨ (a = i+1 ∧ b = i))
    (same : lane height a = lane height b) :
    ¬ (Below height a x ∧ Below height x b) := by
  rintro ⟨ax, xb⟩
  unfold Below at ax xb
  omega

/-- For every integer walk with unit steps, distinct hinges of the same
physical parity cannot alternate in the lane order. Orient each hinge by
its candidate order in the alternation; the variables may name either end. -/
theorem no_same_parity_alternation (height : Nat → Int)
    (unit : ∀ i, height (i+1) = height i + 1 ∨ height (i+1) = height i - 1)
    {i j a b c d : Nat} (different : i ≠ j) (samePage : i % 2 = j % 2)
    (endsI : (a = i ∧ b = i+1) ∨ (a = i+1 ∧ b = i))
    (endsJ : (c = j ∧ d = j+1) ∨ (c = j+1 ∧ d = j)) :
    ¬ (Below height a c ∧ Below height c b ∧ Below height b d) := by
  rintro ⟨ac, cb, bd⟩
  have hac := lane_le_of_below ac
  have hcb := lane_le_of_below cb
  have hbd := lane_le_of_below bd
  have boundsI := corridor_bounds height unit endsI
  have boundsJ := corridor_bounds height unit endsJ
  have parityI := parity height unit (i+1)
  have parityJ := parity height unit (j+1)
  have equalCorridor : height (i+1) = height (j+1) := by omega
  have notBounceI : lane height a ≠ lane height b :=
    fun eq => bounce_cannot_split height endsI eq ⟨ac, cb⟩
  have notBounceJ : lane height c ≠ lane height d :=
    fun eq => bounce_cannot_split height endsJ eq ⟨cb, bd⟩
  have sameLow : lane height a = lane height c := by omega
  have sameHigh : lane height b = lane height d := by omega
  have oppositeParity : lane height a % 2 ≠ lane height b % 2 := by omega
  unfold Below at ac bd
  omega

/-- Marks on distinct prescribed lanes compare solely by their lane numbers,
regardless of the direction used to order the unmarked stamps on each lane. -/
theorem marked_order (height : Nat → Int) {a b : Nat}
    (distinctLanes : lane height a ≠ lane height b) :
    Below height a b ↔ lane height a < lane height b := by
  simp [Below, distinctLanes]

end MapFolding.UniversalOrder
