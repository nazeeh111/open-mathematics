import Golay

namespace BinaryWitness
open Golay

theorem binary_bits (n m : Nat) : binary n (rowA m) := by
  intro i _; unfold rowA; split <;> simp

def allLags (n a b : Nat) :=
  (List.range (n-1)).all fun i => decide (corr n (i+1) (rowA a) + corr n (i+1) (rowA b) = 0)

theorem confirmed (n a b : Nat) (ok : allLags n a b=true) :
    binary n (rowA a) ∧ binary n (rowA b) ∧ complementary n (rowA a) (rowA b) := by
  refine ⟨binary_bits n a,binary_bits n b,?_⟩
  intro k hk hn
  have z := List.all_eq_true.mp ok (k-1) (List.mem_range.mpr (by omega))
  have result := of_decide_eq_true z
  simpa only [show k-1+1=k by omega] using result

/-- A positive power-product equal to n has each of its factors at most n. -/
theorem outside_family (n A B C : Nat)
    (ha : n<2^A) (hb : n<10^B) (hc : n<26^C)
    (finite : ∀ a : Fin A, ∀ b : Fin B, ∀ c : Fin C, n≠2^a.val*10^b.val*26^c.val) :
    ¬family n := by
  rintro ⟨a,b,c,eq⟩
  have p : 0<2^a := Nat.pow_pos (by decide)
  have q : 0<10^b := Nat.pow_pos (by decide)
  have r : 0<26^c := Nat.pow_pos (by decide)
  have first : 2^a≤n := eq ▸ Nat.le_trans (Nat.le_mul_of_pos_right _ q) (Nat.le_mul_of_pos_right _ r)
  have second : 10^b≤n := eq ▸ Nat.le_trans (Nat.le_mul_of_pos_left _ p) (Nat.le_mul_of_pos_right _ r)
  have third : 26^c≤n := eq ▸ Nat.le_mul_of_pos_left _ (Nat.mul_pos p q)
  have bound (base i j : Nat) (pos : 0<base) (h : base^i≤n) (hi : n<base^j) : i<j := by
    by_cases small : i<j
    · exact small
    · have le := Nat.pow_le_pow_right pos (show j≤i by omega)
      omega
  exact finite ⟨a,bound 2 a A (by decide) first ha⟩ ⟨b,bound 10 b B (by decide) second hb⟩
    ⟨c,bound 26 c C (by decide) third hc⟩ eq

theorem length146_outside : ¬family 146 := by
  apply outside_family 146 8 3 2 <;> decide

/-- A successful exact lag check at 146 would settle the unrestricted existential question. -/
theorem at146 (a b : Nat) (ok : allLags 146 a b = true) : OutsideWitness :=
  ⟨146,by decide,length146_outside,rowA a,rowA b,confirmed 146 a b ok⟩

#print axioms at146
end BinaryWitness
