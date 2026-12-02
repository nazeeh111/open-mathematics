import Lean

namespace DecisionTreeLearning.DiscountProduct

universe u v w x

variable {A : Type u} {B : Type v}
variable {MoveA : A → Type w} {MoveB : B → Type x}

/-- A bounded policy can stop at any horizon, or split one state and continue
in each outcome while leaving the other state unchanged. -/
inductive Policy
    (stepA : (a : A) → MoveA a → Bool → A)
    (stepB : (b : B) → MoveB b → Bool → B) : Nat → A → B → Type (max u v w x)
  | stop {depth a b} : Policy stepA stepB depth a b
  | splitA {depth a b} (move : MoveA a)
      (left : Policy stepA stepB depth (stepA a move false) b)
      (right : Policy stepA stepB depth (stepA a move true) b) :
      Policy stepA stepB (depth + 1) a b
  | splitB {depth a b} (move : MoveB b)
      (left : Policy stepA stepB depth a (stepB b move false))
      (right : Policy stepA stepB depth a (stepB b move true)) :
      Policy stepA stepB (depth + 1) a b

variable {stepA : (a : A) → MoveA a → Bool → A}
variable {stepB : (b : B) → MoveB b → Bool → B}

/-- At each split the unscaled score weights each outcome by `p/q` when
`q > 0`. Padding each terminal reward by the unused power of `q`
gives an integer score with common denominator `q ^ depth`. -/
def score (p q : Nat) (rewardA : A → Nat) (rewardB : B → Nat) :
    {depth : Nat} → {a : A} → {b : B} → Policy stepA stepB depth a b → Nat
  | depth, a, b, .stop => q ^ depth * rewardA a * rewardB b
  | _, _, _, .splitA _ left right =>
      p * (score p q rewardA rewardB left + score p q rewardA rewardB right)
  | _, _, _, .splitB _ left right =>
      p * (score p q rewardA rewardB left + score p q rewardA rewardB right)

private theorem liftSplitBound (p q depth left right value other : Nat)
    (bound : p * (left + right) ≤ q * value) :
    p * (q ^ depth * left * other + q ^ depth * right * other) ≤
      q ^ (depth + 1) * value * other := by
  calc
    p * (q ^ depth * left * other + q ^ depth * right * other) =
        q ^ depth * (p * (left + right)) * other := by
      simp [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ q ^ depth * (q * value) * other :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bound)
    _ = q ^ (depth + 1) * value * other := by
      simp [Nat.pow_succ, Nat.mul_assoc]

/-- Separate supersolutions bound every adaptive interleaving of splits.
The theorem is stated after clearing denominators. -/
theorem score_le_product (p q : Nat)
    (rewardA valueA : A → Nat) (rewardB valueB : B → Nat)
    (stopA : ∀ a, rewardA a ≤ valueA a)
    (stopB : ∀ b, rewardB b ≤ valueB b)
    (splitA : ∀ a (move : MoveA a),
      p * (valueA (stepA a move false) + valueA (stepA a move true)) ≤ q * valueA a)
    (splitB : ∀ b (move : MoveB b),
      p * (valueB (stepB b move false) + valueB (stepB b move true)) ≤ q * valueB b)
    {depth : Nat} {a : A} {b : B} (policy : Policy stepA stepB depth a b) :
    score p q rewardA rewardB policy ≤ q ^ depth * valueA a * valueB b := by
  induction policy with
  | @stop depth a b =>
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (stopA a)) (stopB b)
  | @splitA depth a b move left right ihLeft ihRight =>
    unfold score
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add ihLeft ihRight))
      (liftSplitBound p q depth _ _ _ _ (splitA a move))
  | @splitB depth a b move left right ihLeft ihRight =>
    unfold score
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add ihLeft ihRight))
    simpa only [Nat.mul_assoc, Nat.mul_comm (valueA a)] using
      (liftSplitBound p q depth _ _ _ _ (splitB b move))

#print axioms score_le_product

end DecisionTreeLearning.DiscountProduct
