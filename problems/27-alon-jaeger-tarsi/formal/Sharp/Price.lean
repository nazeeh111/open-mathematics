import Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multiplying index bounds

The last unit is subtracted for five or more cosets so that strictness
persists in the induction as well as in the final statement.
-/
namespace AJT.Cosets

def price (m : ℕ) : ℕ :=
  if m ≤ 3 then 2^(m-1) else if m = 4 then 9 else 3^(m-2)-1

lemma price_large {m : ℕ} (h : 4 ≤ m) :
    3^(m-2)-1 ≤ price m ∧ price m ≤ 3^(m-2) := by
  by_cases e : m=4
  · subst m; decide
  simp [price,show ¬ m ≤ 3 by omega,e]

lemma price_small {m : ℕ} (h : m ≤ 1) : price m = 1 := by
  simp [price,show m ≤ 3 by omega, Nat.sub_eq_zero_of_le h]

lemma three_price {m : ℕ} (h : 3 ≤ m) : price m ≤ 4*3^(m-3) := by
  by_cases e : m=3
  · subst m; decide
  apply (price_large (show 4 ≤ m by omega)).2.trans
  rw [show m-2=m-3+1 by omega,pow_succ,mul_comm 4]
  exact Nat.mul_le_mul_left _ (by decide)

lemma two_price {m : ℕ} (h : 2 ≤ m) : price m ≤ 2*3^(m-2) := by
  by_cases e : m=2
  · subst m; decide
  apply (three_price (show 3 ≤ m by omega)).trans
  rw [show m-2=m-3+1 by omega,pow_succ]
  omega

lemma price_mono : Monotone price := by
  apply monotone_nat_of_le_succ
  intro m
  by_cases l : m ≤ 3
  · have a : ∀ i : Fin 4, price i.val ≤ price (i.val+1) := by decide
    exact a ⟨m,by omega⟩
  apply (price_large (show 4 ≤ m by omega)).2.trans
  apply le_trans _ (price_large (show 4 ≤ m+1 by omega)).1
  rw [show m+1-2=m-2+1 by omega,pow_succ]
  have b : 0 < 3^(m-2) := pow_pos (by decide) _
  omega

lemma price_pos (m : ℕ) : 1 ≤ price m := by
  exact le_trans (by decide : 1 ≤ price 0) (price_mono (Nat.zero_le m))

lemma binary_price (m : ℕ) : 2^(m-1) ≤ price m := by
  by_cases h : m ≤ 3
  · simp [price,h]
  have a : 4 ≤ m := by omega
  apply le_trans _ (price_large a).1
  have b : 2^(m-1) < 3^(m-2) := by
    induction m, a using Nat.le_induction with
    | base => decide
    | succ m l ih =>
      rw [show m+1-1=m-1+1 by omega,show m+1-2=m-2+1 by omega,pow_succ,pow_succ]
      omega
  omega

lemma combine_aux {a b m : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (h : a+b ≤ m+1) :
    price a * price b ≤ price m := by
  apply (Nat.mul_le_mul (three_price ha) (two_price hb)).trans
  apply le_trans _ (price_large (show 4 ≤ m by omega)).1
  have v := Nat.pow_le_pow_right (by decide : 0 < 3)
    (show a-3+(b-2) ≤ m-4 by omega)
  rw [pow_add] at v
  rw [show m-2=m-4+2 by omega,pow_add]
  have pos : 0 < 3^(m-4) := pow_pos (by decide) _
  rw [show 4*3^(a-3)*(2*3^(b-2)) = 8*(3^(a-3)*3^(b-2)) by ring]
  norm_num
  omega

lemma combine {a b m : ℕ} (h : a-1+(b-1) ≤ m-1) :
    price a * price b ≤ price m := by
  by_cases x : a ≤ 1
  · rw [price_small x,one_mul]
    by_cases y : b ≤ 1
    · rw [price_small y]; exact price_pos _
    exact price_mono (by omega)
  by_cases y : b ≤ 1
  · rw [price_small y,mul_one]; exact price_mono (by omega)
  by_cases e : a=2
  · by_cases f : b=2
    · subst a
      subst b
      exact le_trans (by decide : price 2 * price 2 ≤ price 3) (price_mono (by omega))
    rw [mul_comm]; exact combine_aux (by omega) (by omega) (by omega)
  exact combine_aux (by omega) (by omega) (by omega)

lemma price_upper (m : ℕ) : price m ≤ max (2^(m-1)) (3^(m-2)) := by
  by_cases q : m ≤ 3
  · rw [price,if_pos q]; exact le_max_left _ _
  exact (price_large (show 4 ≤ m by omega)).2.trans (le_max_right _ _)

lemma price_strict {m : ℕ} (h : 5 ≤ m) : price m < 3^(m-2) := by
  rw [price,if_neg (by omega),if_neg (by omega)]
  have pos : 0 < 3^(m-2) := pow_pos (by decide) _
  omega

#print axioms combine
end AJT.Cosets
