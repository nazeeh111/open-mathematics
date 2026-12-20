import MatrixWeights.Scalar

/-!
# Scalar constructions for primes at least 37

The four six-letter sets and the doubling argument are due to Qian Peng
and Peiwei Wu, The Alon–Jaeger–Tarsi conjecture for primes at least 37
(2026), Theorem 1. This proof uses the least power exceeding half the
modulus and the real translated criterion in Scalar.lean.
-/
namespace AJT.Weights
open Finset
variable {p : ℕ}

def powers (p k : ℕ) : Finset (ZMod p) :=
  insert 0 ((range (k+1)).image (fun j => (2 : ZMod p)^j))

lemma power_size (k : ℕ) : (powers p k).card ≤ k+2 := by
  unfold powers
  apply (card_insert_le _ _).trans
  exact Nat.succ_le_succ (card_image_le.trans (card_range _).le)

lemma doubles_escape [NeZero p] (k : ℕ) (enough : p / 2 < 2^k)
    (odd : 2*(p/2) < p) : Escapes (powers p k) := by
  intro b hb a
  by_contra! bad
  let x (j : ℕ) := (2 : ZMod p)^j * b - a
  let y := -a
  have hy : y.val ≤ p / 2 := by
    simpa only [y,zero_mul,zero_sub] using bad 0 (mem_insert_self _ _)
  have hx (j : ℕ) (hj : j ≤ k) : (x j).val ≤ p / 2 :=
    bad _ (mem_insert_of_mem (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩))
  have sep : (x 0).val ≠ y.val := fun e => hb (by
    have h := ZMod.val_injective p e
    simpa [x,y,sub_eq_add_neg] using h)
  let delta (j : ℕ) := ((x j).val : ℤ) - y.val
  have step (j : ℕ) (hj : j < k) : delta (j+1) = 2 * delta j := by
    have l := hx j hj.le
    have r := hx (j+1) hj
    have e : x (j+1) + y = x j + x j := by
      unfold x y
      rw [pow_succ]
      ring
    have f := congrArg ZMod.val e
    rw [ZMod.val_add_of_lt (by omega), ZMod.val_add_of_lt (by omega)] at f
    unfold delta
    omega
  have bound (j : ℕ) (hj : j ≤ k) : (2 : ℤ)^j ≤ |delta j| := by
    induction j with
    | zero =>
      have hn : delta 0 ≠ 0 := by unfold delta; omega
      rw [pow_zero]
      rcases lt_or_gt_of_ne hn with h|h
      · exact le_trans (by omega : (1:ℤ) ≤ -delta 0) (neg_le_abs _)
      exact le_trans (by omega : (1:ℤ) ≤ delta 0) (le_abs_self _)
    | succ j ih =>
      rw [step _ hj,pow_succ',abs_mul,abs_of_pos (by decide : (0 : ℤ) < 2)]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (by decide)
  have low : ((p / 2 : ℕ) : ℤ) < (2 : ℤ)^k := by exact_mod_cast enough
  have limit : |delta k| ≤ ((p / 2 : ℕ) : ℤ) := by
    have h := hx k le_rfl
    unfold delta
    rw [abs_le]
    constructor <;> omega
  exact (not_le_of_gt low) ((bound k le_rfl).trans limit)

private theorem square_doubling (k : ℕ) (hk : 6 ≤ k) : (k+2)^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    nlinarith

theorem large_set (hp : 53 ≤ p) (odd : 2*(p/2) < p) :
    ∃ A : Finset (ZMod p), Escapes A ∧ A.card^2 < p := by
  haveI : NeZero p := ⟨by omega⟩
  have bound : ∃ k : ℕ, p/2 < 2^k := by
    refine ⟨p/2,?_⟩
    induction p/2 with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  let k := Nat.find bound
  refine ⟨powers p k,doubles_escape k (Nat.find_spec bound) odd,?_⟩
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (power_size _) 2)
  by_cases hk : k ≤ 5
  · have t := Nat.pow_le_pow_left (show k+2 ≤ 7 by omega) 2
    omega
  have h := Nat.find_min bound (show k-1 < k by omega)
  have low : 2^k ≤ 2*(p/2) := by
    have e : 2^k = 2^(k-1)*2 := by rw [← pow_succ,show k-1+1 = k by omega]
    omega
  exact lt_of_le_of_lt ((square_doubling k (by omega)).trans low) odd

set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

theorem scalar_range (hp : Nat.Prime p) (lo : 37 ≤ p) :
    ∃ A : Finset (ZMod p), Escapes A ∧ A.card^2 < p := by
  have hodd := hp.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := hodd
  by_cases big : 53 ≤ p
  · exact large_set big (by omega)
  have cases : p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 := by
    have h : p = 37 ∨ p = 39 ∨ p = 41 ∨ p = 43 ∨ p = 45 ∨ p = 47 ∨ p = 49 ∨ p = 51 := by
      omega
    rcases h with h|h|h|h|h|h|h|h <;> rw [h] at hp ⊢ <;> first | decide | exact False.elim (by revert hp; decide)
  rcases cases with rfl|rfl|rfl|rfl
  · refine ⟨{0,1,2,5,21,31},?_,by decide⟩
    unfold Escapes
    decide +kernel
  · refine ⟨{0,1,10,16,18,37},?_,by decide⟩
    unfold Escapes
    decide +kernel
  · refine ⟨{0,1,2,11,31,37},?_,by decide⟩
    unfold Escapes
    decide +kernel
  · refine ⟨{0,1,2,5,20,40},?_,by decide⟩
    unfold Escapes
    decide +kernel

theorem above [Fact p.Prime] (lo : 37 ≤ p)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ZMod p)) (hm : IsUnit M) (a b : ι → ZMod p) :
    ∃ x : ι → ZMod p, (∀ i, x i ≠ a i) ∧ (∀ i, M.mulVec x i ≠ b i) := by
  have hp : Nat.Prime p := Fact.out
  obtain ⟨h,eq⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨A,esc,cost⟩ := scalar_range hp lo
  exact of_escapes A (by omega) (h := h) (by omega) esc cost M hm a b

#print axioms above
end AJT.Weights
