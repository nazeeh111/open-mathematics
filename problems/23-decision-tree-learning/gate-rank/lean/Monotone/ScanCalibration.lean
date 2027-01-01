import Monotone.RankBudget

/-! A finite test that locates the first zero in an unknown order.
Scores are calculated using the same family of backgrounds on all
candidate positions. The witnesses need not occur just once. -/
namespace CubeTree.ScanCalibration
open Finset
variable {I : Type}

/-- With each other row known to fail, v is the number of inspections
beyond two in the designated row. -/
def responses (D : Finset I) (X : I → ℕ) (mid v : ℕ) : Finset I :=
  D.filter fun i => mid < X i + v

theorem nested (D : Finset I) (X : I → ℕ) (mid : ℕ)
    {a b : ℕ} (h : a ≤ b) :
    responses D X mid a ⊆ responses D X mid b := by
  intro i hi
  obtain ⟨iD,ai⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨iD,by omega⟩

theorem separates (D : Finset I) (X : I → ℕ) (mid : ℕ)
    {a b : ℕ} (h : a < b) (meet : ∃ i ∈ D, X i + a = mid) :
    (responses D X mid a).card < (responses D X mid b).card := by
  apply card_lt_card
  refine ⟨nested D X mid h.le,?_⟩
  intro rev
  obtain ⟨i,iD,edge⟩ := meet
  have inc : i ∈ responses D X mid b := mem_filter.mpr ⟨iD,by omega⟩
  have bad := (mem_filter.mp (rev inc)).2
  omega

theorem recover (D : Finset I) (X : I → ℕ) (mid w a b : ℕ)
    (cover : ∀ v < w, ∃ i ∈ D, X i + v = mid)
    (maxb : b ≤ w) :
    (responses D X mid a).card < (responses D X mid b).card ↔ a < b := by
  constructor
  · intro h
    by_contra! ge
    exact Nat.not_le_of_lt h (card_le_card (nested D X mid ge))
  · intro h
    exact separates D X mid h (cover a (by omega))

/-- If ranks agree on a collection of comparisons and all recorded
counts differ, the returned sorting order is right, even for a small
collection of backgrounds. -/
theorem strictOrder (D : Finset I) (X : I → ℕ) (mid a b : ℕ)
    (distinct : (responses D X mid a).card ≠ (responses D X mid b).card) :
    (responses D X mid a).card < (responses D X mid b).card ↔ a < b := by
  constructor
  · intro h
    by_contra! bad
    exact Nat.not_le_of_lt h (card_le_card (nested D X mid bad))
  · intro h
    exact lt_of_le_of_ne (card_le_card (nested D X mid h.le)) distinct

/-- The two remaining offsets can realize 0 and w-v. The other two
halves of the sample are reflections with matching sums. -/
theorem midpoint (a b w p v : ℕ) (matchSum : a+b = p*w) (short : v ≤ w) :
    a+b+0+(w-v)+v = (p+1)*w := by
  rw [Nat.add_mul,one_mul]
  omega

/-- A scan can use any interleaving consistent with the order in each
trial. Reading all marks first costs one slot per trial. -/
theorem remaining (A : Finset I) (length : I → ℕ) (cost : ℕ)
    (positive : ∀ i ∈ A, 0 < length i)
    (overflow : cost < A.card + ∑ i ∈ A, (length i-1)) :
    cost < ∑ i ∈ A, length i := by
  have h : ∑ i ∈ A, length i = A.card + ∑ i ∈ A, (length i-1) := by
    calc
      _ = ∑ i ∈ A, (1+(length i-1)) :=
        sum_congr rfl fun i hi => by have := positive i hi; omega
      _ = _ := by simp [sum_add_distrib]
  exact h.symm ▸ overflow

theorem twoSets {a b i j g : ℚ} (pos : 0 < g)
    (useful : 0 < max a b) (ht : i ≤ (g/3)*a) (bt : j ≤ (g/3)*b) :
    i+j < g * max a b := by
  have h := mul_pos pos useful
  linarith [mul_le_mul_of_nonneg_left (le_max_left a b) pos.le,
    mul_le_mul_of_nonneg_left (le_max_right a b) pos.le]

/-- Comparing errors of a limited predictor and the tree. All bad
events in the argument have already been bounded without conditioning. -/
theorem chargeTail {err stopped p q z e : ℚ}
    (weak : 1/2-2*p-z ≤ stopped)
    (agree : stopped ≤ err+q+4*p+z)
    (accurate : err ≤ e) :
    1/2-e-6*p-2*z ≤ q := by linarith

theorem forceLeaves (q leaves nodes : ℕ) (mass : 2^q ≤ 64*nodes)
    (inside : nodes ≤ leaves) (large : 6 ≤ q) :
    2^(q-6) ≤ leaves := by
  rw [show q = 6+(q-6) by omega,pow_add] at mass
  norm_num at mass
  omega

end CubeTree.ScanCalibration
