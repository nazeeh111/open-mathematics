import PCCheck

/-!
A deterministic rank witness over the binary field. Its proof uses a
homomorphism into an arbitrary group, in order to apply it directly
to powers of the central discrepancies of the interchange rules.
-/

namespace UniversalInvolutionGroup.PC.Certificate

variable {A : Type} {G : GroupLaws A} (L : G.Linear)

theorem extra_zero {i : Nat} (h : ∀ j, i < j → j < size → L.φ (pivot j) = G.one)
    (fuel code : Nat) : L.φ (extra i fuel code) = G.one := by
  induction fuel generalizing code with
  | zero => exact L.zero
  | succ fuel ih =>
    rw [extra]
    split
    · exact L.zero
    · dsimp only
      split
      · rename_i p
        rw [L.add,h _ p.1 p.2,ih,G.oneMul]
      · exact ih _

theorem pivots_zero (rows : ∀ i, i < size → L.φ (expected i) = G.one) :
    ∀ i, i < size → L.φ (pivot i) = G.one := by
  have aux (fuel i : Nat) (le : size ≤ i+fuel) (hi : i < size) :
      L.φ (pivot i) = G.one := by
    induction fuel generalizing i with
    | zero => omega
    | succ fuel ih =>
      have h := rows i hi
      rw [expected,L.add,extra_zero L (fun j ij => ih j (by omega)),G.mulOne] at h
      exact h
  exact fun i hi => aux size i (by omega) hi

theorem remove_top {x i : Nat} (lo : 2^i ≤ x) (hi : x < 2^(i+1)) :
    x ^^^ 2^i < 2^i := by
  have one : x / 2^i = 1 := by
    have up : x / 2^i < 2 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)).mpr
        (by rw [Nat.pow_succ,Nat.mul_comm] at hi; exact hi)
    have dn : 1 ≤ x / 2^i :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos i)).mpr (by rw [Nat.one_mul]; exact lo)
    omega
  have q : (x ^^^ 2^i)/2^i = 0 := by
    rw [Nat.xor_div_two_pow,one,Nat.div_self (Nat.two_pow_pos i),Nat.xor_self]
  have le := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)).mp
    (show (x ^^^ 2^i)/2^i < 1 by omega)
  rwa [Nat.one_mul] at le

theorem rank_full (rows : ∀ i, i < size → L.φ (expected i) = G.one) :
    ∀ r, r < size → L.φ (2^r) = G.one := by
  have piv := pivots_zero L rows
  have aux (k : Nat) (hk : k ≤ size) (x : Nat) (hx : x < 2^k) : L.φ x = G.one := by
    induction k generalizing x with
    | zero =>
      have e : x = 0 := by rw [Nat.pow_zero] at hx; omega
      rw [e, L.zero]
    | succ k ih =>
      have lt : k < size := hk
      by_cases lo : x < 2^k
      · exact ih (Nat.le_of_lt lt) _ lo
      have rem : remainder k < 2^k := Nat.mod_lt _ (Nat.two_pow_pos _)
      have small : x ^^^ pivot k < 2^k := by
        rw [pivot,← Nat.xor_assoc]
        exact Nat.xor_lt_two_pow (remove_top (by omega) hx) rem
      have q := ih (Nat.le_of_lt lt) _ small
      rwa [L.add,piv _ lt,G.mulOne] at q
  intro r hr
  exact aux (r+1) hr _ (by rw [Nat.pow_succ]; have := Nat.two_pow_pos r; omega)

#print axioms rank_full

end UniversalInvolutionGroup.PC.Certificate
