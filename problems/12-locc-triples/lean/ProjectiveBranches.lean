import Clifford

namespace LOCC.ProjectiveBranches

def conjugate [Mul A] (u inverse a : A) : A := (u * a) * inverse

/-- The centered sign operator is P - (I - P). -/
def sign [OfNat A 1] [Sub A] (p : A) : A := p - (1 - p)

/-- A subtraction-preserving symmetry taking a projector to its complement
    reverses its sign. This part does not require multiplication. -/
theorem sign_reversed_of_complement [OfNat A 1] [Sub A] [Neg A]
    (f : A → A) (fixes_one : f 1 = 1)
    (preserves_sub : ∀ a b : A, f (a - b) = f a - f b)
    (complement_involution : ∀ a : A, 1 - (1 - a) = a)
    (neg_sub : ∀ a b : A, -(a - b) = b - a)
    (p : A) (flips : f p = 1 - p) :
    f (sign p) = -(sign p) := by
  simp only [sign, preserves_sub, fixes_one, flips, complement_involution, neg_sub]

/-- A complementary-projector conjugation implies anticommutation.
    The hypotheses use the inverse identities and the distributive laws needed
    for this direction. -/
theorem anticommutes_of_complement [OfNat A 1] [Mul A] [Sub A] [Neg A]
    (assoc : ∀ a b c : A, (a * b) * c = a * (b * c))
    (mul_one : ∀ a : A, a * 1 = a)
    (mul_sub : ∀ a b c : A, a * (b - c) = a * b - a * c)
    (sub_mul : ∀ a b c : A, (a - b) * c = a * c - b * c)
    (neg_mul : ∀ a b : A, (-a) * b = -(a * b))
    (complement_involution : ∀ a : A, 1 - (1 - a) = a)
    (neg_sub : ∀ a b : A, -(a - b) = b - a)
    (u inverse p : A)
    (inverse_mul_u : inverse * u = 1) (u_mul_inverse : u * inverse = 1)
    (flips : conjugate u inverse p = 1 - p) :
    u * sign p = -(sign p * u) := by
  have fixes_one : conjugate u inverse 1 = 1 := by
    simpa only [conjugate, mul_one] using u_mul_inverse
  have preserves_sub : ∀ a b : A,
      conjugate u inverse (a - b) = conjugate u inverse a - conjugate u inverse b := by
    intro a b
    simp only [conjugate, mul_sub, sub_mul]
  have reversed := sign_reversed_of_complement (conjugate u inverse)
    fixes_one preserves_sub complement_involution neg_sub p flips
  have multiplied := congrArg (fun a => a * u) reversed
  simpa only [conjugate, assoc, inverse_mul_u, mul_one, neg_mul] using multiplied

/-- Conversely, conjugation reverses the sign of the complement of P.
    Injectivity of the sign map is the cancellation of doubling used to
    recover the projector from its sign (valid over complex matrices). -/
theorem complement_of_anticommutes [OfNat A 1] [Mul A] [Sub A] [Neg A]
    (assoc : ∀ a b c : A, (a * b) * c = a * (b * c))
    (mul_one : ∀ a : A, a * 1 = a)
    (mul_sub : ∀ a b c : A, a * (b - c) = a * b - a * c)
    (sub_mul : ∀ a b c : A, (a - b) * c = a * c - b * c)
    (neg_mul : ∀ a b : A, (-a) * b = -(a * b))
    (complement_involution : ∀ a : A, 1 - (1 - a) = a)
    (neg_sub : ∀ a b : A, -(a - b) = b - a)
    (sign_injective : ∀ a b : A, sign a = sign b → a = b)
    (u inverse p : A) (u_mul_inverse : u * inverse = 1)
    (anti : u * sign p = -(sign p * u)) :
    conjugate u inverse p = 1 - p := by
  have conjugation_reverses :
      conjugate u inverse (sign p) = -(sign p) := by
    have h := congrArg (fun a => a * inverse) anti
    simpa only [conjugate, neg_mul, assoc, u_mul_inverse, mul_one] using h
  have centered : conjugate u inverse (sign p) = sign (conjugate u inverse p) := by
    simp only [conjugate, sign, mul_sub, sub_mul, mul_one, u_mul_inverse]
  apply sign_injective
  rw [← centered, conjugation_reverses]
  simp only [sign, complement_involution, neg_sub]

/-- The difference of two complementary orthogonal idempotents squares to one. -/
theorem sign_squares_to_one [Zero A] [OfNat A 1] [Add A] [Mul A] [Sub A]
    (mul_sub : ∀ a b c : A, a * (b - c) = a * b - a * c)
    (sub_mul : ∀ a b c : A, (a - b) * c = a * c - b * c)
    (sub_zero : ∀ a : A, a - 0 = a)
    (sub_zero_sub : ∀ a b : A, a - (0 - b) = a + b)
    (p q : A) (complement : q = 1 - p) (sum_one : p + q = 1)
    (p_idempotent : p * p = p) (q_idempotent : q * q = q)
    (pq_zero : p * q = 0) (qp_zero : q * p = 0) :
    sign p * sign p = 1 := by
  simp only [sign, ← complement, sub_mul, mul_sub, p_idempotent, q_idempotent,
    pq_zero, qp_zero, sub_zero, sub_zero_sub, sum_one]

section PauliExamples

open LOCC.Clifford

def firstHalf : Matrix 4 :=
  tensor (fun i j => if i = 0 ∧ j = 0 then (1, 0) else (0, 0)) identity

def secondHalf : Matrix 4 :=
  tensor (fun i j => if i = 1 ∧ j = 1 then (1, 0) else (0, 0)) identity

theorem pauli_swaps_halves :
    ∀ i j : Fin 4, compose (compose (tensor X identity) firstHalf) (tensor X identity) i j =
        secondHalf i j := by
  decide

theorem pauli_anticommutes_with_sign :
    ∀ i j : Fin 4, compose (tensor X identity) (tensor Z identity) i j =
      neg (compose (tensor Z identity) (tensor X identity) i j) := by
  decide

theorem sign_commutes_with_itself_at_00 :
    compose (tensor Z identity) (tensor Z identity) 0 0 ≠
      neg (compose (tensor Z identity) (tensor Z identity) 0 0) := by
  decide

end PauliExamples

end LOCC.ProjectiveBranches
