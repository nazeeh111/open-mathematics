import Direct.SliceInterpolate

/-! The explicit cost in terms of total charge, without other parameters. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Slice
set_option maxHeartbeats 360000

theorem bits_for_cover {M : ℕ} (h : 1 ≤ M) :
    ∃ l : ℕ, 4*M ≤ 2^l ∧ 2^l ≤ 8*M := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction n with
  | zero => exact ⟨2, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨l,a,b⟩ := ih
    by_cases c : 4*(1+(n+1)) ≤ 2^l
    · exact ⟨l,c,by omega⟩
    exact ⟨l+1,by rw [pow_succ]; omega,by rw [pow_succ]; omega⟩

theorem estimate {n M d l : ℕ} (h : 1 ≤ M) (bound : n ≤ M) (qty : 2^l ≤ 8*M) :
    (n * 2^(d*l)+1)^d * (M^d)^9 ≤ (8*M)^(d*(d+10)) := by
  have left : n * 2^(d*l)+1 ≤ (8*M)^(d+1) := by
    have r := Nat.mul_le_mul bound (Nat.pow_le_pow_left qty d)
    rw [← pow_mul, Nat.mul_comm l d] at r
    have e : 0 < M*(8*M)^d := Nat.mul_pos h (Nat.pow_pos (by omega))
    rw [pow_succ', Nat.mul_assoc 8]
    omega
  have u := Nat.pow_le_pow_left left d
  have v := Nat.pow_le_pow_left (Nat.pow_le_pow_left (show M ≤ 8*M by omega) d) 9
  refine (Nat.mul_le_mul u v).trans_eq ?_
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  ring

variable {X R I : Type} [DecidableEq X] [Fintype X] [Ring R]
    {H Z : I → Finset X} {J : Finset I} {a M : ℕ}
    {w : I → R} {p : X → ℕ} {A B : Finset (Finset X)}

def exponent (a : ℕ) := (4*(a+1))*(4*(a+1)+10)

theorem interpolation (on : ∀ x, 1 ≤ p x) (pos : 1 ≤ M)
    (cost : (∑ j ∈ J, ∏ x ∈ H j ∪ Z j, p x) ≤ M)
    (low : ∀ x ∈ A, ∃ P ⊆ x, P.card ≤ a ∧
      ∀ y, P ⊆ y → y ⊆ x → expansion J H Z w y ≠ 0)
    (high : ∀ P ∈ B, P.card ≤ a ∧ ∀ y, P ⊆ y → expansion J H Z w y = 0) :
    ∃ D : Finset (Finset X),
      (∀ x ∈ A, ∃ Y ∈ D, x ⊆ Y) ∧
      (∀ Y ∈ D, ∀ P ∈ B, ¬P ⊆ Y) ∧
      (∑ Y ∈ D, (∏ x ∈ Yᶜ, p x)^9) ≤ (8*M)^(exponent a) := by
  have lim : ∀ j ∈ J, (∏ x ∈ H j ∪ Z j, p x) ≤ M := by
    intro j hj
    exact (single_le_sum (f := fun j => ∏ x ∈ H j ∪ Z j, p x)
      (fun _ _ => Nat.zero_le _) hj).trans cost
  have cap : J.card ≤ M := by
    have b : (∑ _j ∈ J, (1 : ℕ)) ≤ ∑ j ∈ J, ∏ x ∈ H j ∪ Z j, p x := by
      refine sum_le_sum (fun j _ => ?_)
      simpa using weight_mono on (empty_subset (H j ∪ Z j))
    simpa using b.trans cost
  obtain ⟨l,h,g⟩ := bits_for_cover pos
  obtain ⟨D,h₁,h₂,_,h₃⟩ := interpolate rfl
    ((Nat.mul_le_mul_left 4 cap).trans h) on pos lim low high
  exact ⟨D,h₁,h₂,h₃.trans (estimate pos cap g)⟩

end Direct.Slice
