import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Counting small subfamilies of proper Boolean factors

A proper factor of width `c` has `m < 2^c` local solutions. Expand the product
of `1 + m` over all factors. Selecting the term `1` on a set of total width at
most `b` costs a factor of at most `2^b` compared with the full solution count.
This works with natural numbers throughout, including empty products.

The event version uses the actual number of accepted Boolean words. Disjoint
blocks suffice, since the event injects into its block projections together
with freely chosen exterior bits. No equality of the two counts is needed.
-/

open Finset
namespace Direct.Section.Price

variable {ι : Type*}

/-- Eligible subfamilies, including the empty choice. -/
def small (J : Finset ι) (width : ι → ℕ) (b : ℕ) : Finset (Finset ι) :=
  J.powerset.filter fun S => ∑ j ∈ S, width j ≤ b

theorem mem_small {J S : Finset ι} {width : ι → ℕ} {b : ℕ} :
    S ∈ small J width b ↔ S ⊆ J ∧ ∑ j ∈ S, width j ≤ b := by
  simp only [small, mem_filter, mem_powerset]

/-- Counting by the product of the local solution counts. -/
theorem product_bound {J : Finset ι} {width m : ι → ℕ}
    (proper : ∀ j ∈ J, m j < 2 ^ width j) (b : ℕ) :
    (small J width b).card * (∏ j ∈ J, m j) ≤ 2 ^ b * 2 ^ (∑ j ∈ J, width j) := by
  classical
  have expand : (∑ S ∈ J.powerset, ∏ j ∈ J \ S, m j) = ∏ j ∈ J, (1 + m j) := by
    rw [prod_add (fun _ => 1) m]
    simp only [prod_const_one, one_mul]
  have charge (S) (hS : S ∈ small J width b) :
      (∏ j ∈ J, m j) ≤ 2 ^ b * ∏ j ∈ J \ S, m j := by
    obtain ⟨sub, cap⟩ := mem_small.mp hS
    have h : (∏ j ∈ S, m j) ≤ 2 ^ b := by
      calc
        _ ≤ ∏ j ∈ S, 2 ^ width j :=
          prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => (proper j (sub hj)).le
        _ = 2 ^ (∑ j ∈ S, width j) := prod_pow_eq_pow_sum _ _ _
        _ ≤ _ := Nat.pow_le_pow_right (by decide) cap
    rw [← prod_sdiff (f := m) sub, mul_comm]
    exact Nat.mul_le_mul_right _ h
  calc
    _ = ∑ _S ∈ small J width b, ∏ j ∈ J, m j := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ ∑ S ∈ small J width b, 2 ^ b * ∏ j ∈ J \ S, m j := sum_le_sum charge
    _ ≤ ∑ S ∈ J.powerset, 2 ^ b * ∏ j ∈ J \ S, m j :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = 2 ^ b * ∏ j ∈ J, (1 + m j) := by rw [← mul_sum, expand]
    _ ≤ 2 ^ b * ∏ j ∈ J, 2 ^ width j := by
      apply Nat.mul_le_mul_left
      refine prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => ?_
      rw [add_comm]
      exact proper j hj
    _ = _ := by rw [prod_pow_eq_pow_sum]

/-- If the event has density at least `p/q`, then the price multiplier is
at most `q/p`. Denominators are cleared in both the hypothesis and conclusion. -/
theorem of_density {count mass n p q cost : ℕ}
    (bound : count * mass ≤ cost * 2 ^ n) (dense : p * 2 ^ n ≤ q * mass) :
    count * p ≤ cost * q := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (a := 2) (n := n) (by decide))
  calc
    _ = count * (p * 2 ^ n) := Nat.mul_assoc _ _ _
    _ ≤ count * (q * mass) := Nat.mul_le_mul_left _ dense
    _ = count * mass * q := by rw [Nat.mul_comm q, Nat.mul_assoc]
    _ ≤ cost * 2 ^ n * q := Nat.mul_le_mul_right _ bound
    _ = _ := Nat.mul_right_comm _ _ _

variable {X : Type*}

/-- The local words that actually occur on a block. -/
def projection (E : Finset (X → Bool)) (C : Finset X) : Finset (C → Bool) :=
  E.image fun x i => x i

theorem mem_projection {E : Finset (X → Bool)} {C : Finset X} {u : C → Bool} :
    u ∈ projection E C ↔ ∃ x ∈ E, ∀ i : C, x i = u i := by
  simp only [projection, mem_image, funext_iff]

theorem cube_card [DecidableEq X] (C : Finset X) : (univ : Finset (C → Bool)).card = 2 ^ C.card := by
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

variable {E : Finset (X → Bool)} {J : Finset (Finset X)} {b p q : ℕ}

theorem projection_lt {C : Finset X} (miss : ∃ u, u ∉ projection E C) :
    (projection E C).card < 2 ^ C.card := by
  classical
  rw [← cube_card]
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, ?_⟩
  obtain ⟨u, hu⟩ := miss
  exact fun eq => hu (eq.symm ▸ mem_univ u)

variable [DecidableEq X] [Fintype X]

/-- Store the exterior word and one projected word per block. This encoding is
injective even for overlapping blocks. -/
theorem projection_bound (E : Finset (X → Bool)) (J : Finset (Finset X)) :
    E.card ≤ 2 ^ (univ \ J.biUnion id).card * ∏ C ∈ J, (projection E C).card := by
  let K := univ \ J.biUnion id
  rw [← cube_card K, ← card_pi J (projection E), ← card_product]
  let encode (x : X → Bool) : (K → Bool) × (∀ C ∈ J, C → Bool) :=
    (fun i => x i, fun _ _ i => x i)
  apply card_le_card_of_injOn encode
  · intro x hx
    apply mem_product.mpr
    refine ⟨mem_univ _, mem_pi.mpr fun C _ => ?_⟩
    exact mem_projection.mpr ⟨x, hx, fun _ => rfl⟩
  · intro x _ y _ eq
    funext i
    by_cases hi : i ∈ J.biUnion id
    · obtain ⟨C, hc, h⟩ := mem_biUnion.mp hi
      exact congrArg (fun z => z.2 C hc ⟨i, h⟩) eq
    · have hk : i ∈ K := mem_sdiff.mpr ⟨mem_univ _, hi⟩
      exact congrArg (fun z => z.1 ⟨i, hk⟩) eq

/-- A counting bound for arbitrary events and any disjoint family of blocks
with non-full projections. The blocks need not cover all coordinates. -/
theorem event_bound (disj : (J : Set (Finset X)).PairwiseDisjoint id)
    (miss : ∀ C ∈ J, ∃ u, u ∉ projection E C) (b : ℕ) :
    (small J card b).card * E.card ≤ 2 ^ b * 2 ^ Fintype.card X := by
  let K := univ \ J.biUnion id
  have size : K.card + (∑ C ∈ J, C.card) = Fintype.card X := by
    change K.card + (∑ C ∈ J, (id C).card) = Fintype.card X
    rw [← card_biUnion disj]
    exact (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
  have h := product_bound (J := J) (width := card) (m := fun C => (projection E C).card)
    (fun C hC => projection_lt (miss C hC)) b
  calc
    _ ≤ (small J card b).card * (2 ^ K.card * ∏ C ∈ J, (projection E C).card) :=
      Nat.mul_le_mul_left _ (projection_bound E J)
    _ = 2 ^ K.card * ((small J card b).card * ∏ C ∈ J, (projection E C).card) :=
      Nat.mul_left_comm _ _ _
    _ ≤ 2 ^ K.card * (2 ^ b * 2 ^ (∑ C ∈ J, C.card)) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [Nat.mul_left_comm, ← pow_add, size]

/-- At density at least `p/q` there are at most `2^b q/p` candidate supports. -/
theorem small_bound (disj : (J : Set (Finset X)).PairwiseDisjoint id)
    (miss : ∀ C ∈ J, ∃ u, u ∉ projection E C)
    (dense : p * 2 ^ Fintype.card X ≤ q * E.card) (b : ℕ) :
    (small J card b).card * p ≤ 2 ^ b * q :=
  of_density (event_bound disj miss b) dense

end Direct.Section.Price
