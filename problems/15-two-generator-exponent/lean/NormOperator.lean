import Mathlib.Algebra.CharP.Lemmas

/-! The operator argument works in a possibly noncommutative ring.
Only the indicated operators have to commute with one another. -/

namespace CosetNorm

variable {R ι : Type*} [Ring R] {p : ℕ} [Fact p.Prime] [CharP R p]

private theorem sum_pow_eq_card (s : Finset ι) (T : ι → R)
    (comm : ∀ i ∈ s, ∀ j ∈ s, Commute (T i) (T j))
    (ord : ∀ i ∈ s, T i ^ p = 1) : (∑ i ∈ s, T i) ^ p = (s.card : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | @insert a s ha ih =>
    have hcomm : Commute (T a) (∑ i ∈ s, T i) :=
      Commute.sum_right s T (T a) (fun j hj => comm a (by simp) j (by simp [hj]))
    rw [Finset.sum_insert ha, add_pow_char_of_commute p hcomm, ord a (by simp),
      ih (fun i hi j hj => comm i (by simp [hi]) j (by simp [hj]))
        (fun i hi => ord i (by simp [hi])), Finset.card_insert_of_not_mem ha, Nat.cast_add_one,
      add_comm]

/-- The sum of p−1 commuting operators of orders dividing p has p-th power
minus the identity, in every operator ring of prime characteristic p. -/
theorem norm_operator (s : Finset ι) (T : ι → R)
    (size : s.card + 1 = p)
    (comm : ∀ i ∈ s, ∀ j ∈ s, Commute (T i) (T j))
    (ord : ∀ i ∈ s, T i ^ p = 1) : (∑ i ∈ s, T i) ^ p = -1 := by
  rw [sum_pow_eq_card s T comm ord, eq_neg_iff_add_eq_zero, ← Nat.cast_add_one, size]
  exact CharP.cast_eq_zero R p

theorem norm_operator_isUnit (s : Finset ι) (T : ι → R)
    (size : s.card + 1 = p)
    (comm : ∀ i ∈ s, ∀ j ∈ s, Commute (T i) (T j))
    (ord : ∀ i ∈ s, T i ^ p = 1) : IsUnit (∑ i ∈ s, T i) := by
  apply (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp
  rw [norm_operator s T size comm ord]
  exact isUnit_one.neg

#print axioms norm_operator
#print axioms norm_operator_isUnit
end CosetNorm
