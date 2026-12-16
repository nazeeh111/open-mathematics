import Fonollosa

/- Standalone check of Conjecture 1 of arXiv:2607.08366v2 against the public proof
   in sidequestbob/fonollosa-minimum-modulus, commit e6ccf3cfecc7f4f59521d5d495be477a24771944.
   The input here uses nonnegative integers, explicit modular multiplication and any N > 0. -/

namespace ConjectureOne

theorem lower_bound (n N : ℕ) (hn : 2 ≤ n) (hN : 0 < N)
    (a : Fin n → ZMod N) (ha : Function.Injective a)
    (unique : ∀ k : Fin n → ℤ, (∀ i, 0 ≤ k i) → (∑ i, k i) = (n : ℤ) →
        (∑ i, (k i : ZMod N) * a i) = (∑ i, a i) → ∀ i, k i = 1) :
    2 ^ n - 2 ^ (Nat.log 2 n) ≤ N := by
  let _ : NeZero N := ⟨hN.ne'⟩
  have sizes := Fintype.card_le_of_injective a ha
  rw [Fintype.card_fin, ZMod.card] at sizes
  refine (Fonollosa.minimum_modulus n hn).2 ⟨hn.trans sizes, a, ?_⟩
  intro w count sum_eq i
  have wt : (∑ j, (w j : ℤ)) = (n : ℤ) := by exact_mod_cast count
  have eq := unique (fun j => (w j : ℤ)) (fun _ => Int.natCast_nonneg _) wt (by
    simpa only [Int.cast_natCast, nsmul_eq_mul] using sum_eq) i
  exact_mod_cast eq

theorem with_floor (n N r : ℕ) (hn : 2 ≤ n) (hN : 0 < N)
    (lo : 2 ^ r ≤ n) (hi : n < 2 ^ (r + 1))
    (a : Fin n → ZMod N) (ha : Function.Injective a)
    (unique : ∀ k : Fin n → ℤ, (∀ i, 0 ≤ k i) → (∑ i, k i) = (n : ℤ) →
        (∑ i, (k i : ZMod N) * a i) = (∑ i, a i) → ∀ i, k i = 1) :
    2 ^ n ≤ N + 2 ^ r := by
  have h := lower_bound n N hn hN a ha unique
  rw [Nat.log_eq_of_pow_le_of_lt_pow lo hi] at h
  omega

theorem as_set :
    ∀ n N : ℕ, 2 ≤ n → 0 < N → N < 2^n - 2^(Nat.log 2 n) →
      ∀ A : Finset (ZMod N), A.card = n →
        ¬ (∀ k : ZMod N → ℕ, (∑ a ∈ A, k a) = A.card →
          (∑ a ∈ A, (k a : ZMod N) * a) = (∑ a ∈ A, a) → ∀ a ∈ A, k a = 1) :=
  Fonollosa.min_modulus

#print axioms lower_bound
#print axioms with_floor
#print axioms as_set
end ConjectureOne
