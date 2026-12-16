import BinaryRows
namespace PrefixBound
open Polynomial Matrix Finset
open scoped Matrix
set_option maxHeartbeats 360000
set_option Elab.async false
noncomputable section
variable {n p d : ℕ} {A B : ℤ[X]}

lemma pair_even {a b c d : ℤ} (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1) : 2 ∣ a*b+c*d := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> decide

lemma gram_even (sa : Signs n A) (sb : Signs n B) (i j : Fin n) :
    2 ∣ paired n A B i j := by
  rw [paired,Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,←sum_add_distrib]
  apply dvd_sum
  intro k _
  simp only [transpose_apply,toe_apply]
  split_ifs <;> try simp only [zero_mul, mul_zero, add_zero, dvd_zero]
  exact pair_even (sa _ (by omega)) (sa _ (by omega)) (sb _ (by omega)) (sb _ (by omega))

lemma sign_length (sa : Signs n A) (i : Fin n) :
    (toe n A * (toe n A)ᵀ) i i = i.val+1 := by
  rw [Matrix.mul_apply]
  trans ∑ k : Fin n, if k.val ≤ i.val then (1:ℤ) else 0
  · apply sum_congr rfl
    intro k _
    simp only [Matrix.transpose_apply,toe_apply]
    split_ifs
    · rcases sa (i.val-k.val) (by omega) with a|a <;> rw [a] <;> decide
    · exact mul_zero _
  · rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ i.val then (1:ℤ) else 0)]
    trans ∑ k ∈ range (i.val+1), (1:ℤ)
    · symm
      trans ∑ k ∈ range (i.val+1), if k ≤ i.val then (1:ℤ) else 0
      · apply sum_congr rfl
        intro k hk
        simp only [mem_range] at hk
        rw [if_pos (by omega)]
      · apply sum_subset (range_mono (by omega))
        intro k _ h
        rw [mem_range] at h
        rw [if_neg (by omega)]
    · simp

lemma gram_lengths (sa : Signs n A) (sb : Signs n B) :
    (∏ i, rows (concatRows n A B) i i) = 2^n * ((n.factorial:ℕ):ℤ) := by
  simp only [concat_gram, paired,Matrix.add_apply,sign_length sa,sign_length sb,←two_mul]
  rw [prod_mul_distrib, prod_const,card_univ,Fintype.card_fin]
  congr 1
  rw [Fin.prod_univ_eq_prod_range (fun k => (k:ℤ)+1)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_comm]
    congr 1
    exact ih (fun i hi => sa i (by omega)) (fun i hi => sb i (by omega))

#print axioms gram_even
#print axioms gram_lengths
end
end PrefixBound
