import RankRatio
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.IntervalCases

/-!
# A uniform exponential consequence for complete strict rankings

This is a direct application of the first ratio. It avoids any chain
enumeration, real analysis, or floating point computation.
-/
namespace IrvingLeather.RankHistory
open StableMarriage Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
variable {n : ℕ} (p : Profile n)

lemma counts_zero : counts p 0 = 1 := by
  have h : WidthLinks.level (α:=Event p) 0 = {∅} := by
    ext A
    rw [WidthLinks.at_level,card_eq_zero,mem_singleton]
    exact ⟨And.right,fun e => ⟨by rw [e]; simp [WidthLinks.apart],e⟩⟩
  simp [counts,WidthLinks.size,h]

def binBound (N K j : ℕ) := 2^j * N.choose j * K.choose j

lemma binRatio (N K j : ℕ) :
    4*(j+1)^2 * binBound N K (j+1) = (2*(N-j))*(4*(K-j))*binBound N K j := by
  unfold binBound
  rw [pow_succ 2]
  calc
    _ = 8*2^j*(N.choose (j+1)*(j+1))*(K.choose (j+1)*(j+1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq,Nat.choose_succ_right_eq]; ring

theorem from_ratio (j : ℕ) : counts p j ≤ binBound ((n+1)/2) (3*n/4) j := by
  induction j with
  | zero => simp [binBound, counts_zero]
  | succ j ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*(j+1)^2 by positivity)
    rw [binRatio]
    exact (profile_ratio p j).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) ih)

def piece (r : ℚ) (m j : ℕ) : ℚ := r^j * (m.choose j)

lemma total_piece (r : ℚ) (m : ℕ) :
    (∑ j ∈ range (m+1), piece r m j) = (r+1)^m := by
  rw [add_pow]
  simp [piece]

lemma piece_split (r : ℚ) (m j : ℕ) :
    piece r (m+1) (j+1) = r * piece r m j + piece r m (j+1) := by
  simp only [piece,Nat.choose_succ_succ',Nat.cast_add,pow_succ]
  ring

lemma cap_one (m j : ℕ) :
    piece (20/23) (m+1) j ≤ (43/23 : ℚ)^m := by
  induction m generalizing j with
  | zero =>
    match j with
    | 0 => simp [piece]
    | 1 => norm_num [piece]
    | k+2 =>
      rw [piece,Nat.choose_eq_zero_of_lt (by omega)]
      norm_num
  | succ m ih =>
    cases j with
    | zero =>
      simp only [piece,pow_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
      exact one_le_pow₀ (by norm_num)
    | succ j =>
      rw [piece_split,pow_succ]
      linarith only [ih j,ih (j+1)]

lemma product_piece (N K j : ℕ) :
    (binBound N K j : ℚ) = piece (23/10) N j * piece (20/23) K j := by
  rw [piece,piece,binBound]
  push_cast
  rw [mul_mul_mul_comm _ (_ : ℚ),← mul_pow]
  norm_num
  ring

theorem generating_bound (hn : 2 ≤ n) :
    (numStableMatchings p : ℚ) ≤ (33/10 : ℚ)^((n+1)/2) * (43/23 : ℚ)^(3*n/4-1) := by
  let N := (n+1)/2
  let K := 3*n/4
  have eq : K-1+1 = K := by unfold K; omega
  have d := stable_upper p
  have e : (numStableMatchings p : ℚ) ≤ ∑ j ∈ range (n/2+1), (counts p j : ℚ) :=
    by exact_mod_cast d
  have f : (∑ j ∈ range (n/2+1), (counts p j : ℚ)) ≤ ∑ j ∈ range (N+1), (counts p j : ℚ) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by unfold N; omega)) (fun _ _ _ => by positivity)
  refine (e.trans f).trans ?_
  change _ ≤ (33/10 : ℚ)^N * (43/23 : ℚ)^(K-1)
  rw [show (33/10:ℚ) = 23/10+1 by norm_num,← total_piece,Finset.sum_mul]
  apply sum_le_sum
  intro j _
  have h : (counts p j : ℚ) ≤ (binBound N K j : ℚ) := by exact_mod_cast from_ratio p j
  rw [product_piece] at h
  have c := cap_one (K-1) j
  rw [eq] at c
  exact h.trans (mul_le_mul_of_nonneg_left c (by unfold piece; positivity))

lemma elementary (n : ℕ) (hn : 2 ≤ n) :
    (33/10 : ℚ)^((n+1)/2) * (43/23 : ℚ)^(3*n/4-1) ≤ (581/200 : ℚ)^n := by
  let a : ℚ := 33/10
  let b : ℚ := 43/23
  let c : ℚ := 581/200
  have ab : a^2 ≤ b^4 := by unfold a b; norm_num
  have d : a^2*b^3 ≤ c^4 := by unfold a b c; norm_num
  have ha : 1 ≤ a := by unfold a; norm_num
  have hb : 1 ≤ b := by unfold b; norm_num
  have hc : 0 ≤ c := by unfold c; norm_num
  have p : (a^((n+1)/2)*b^(3*n/4-1))^4 ≤ (c^n)^4 := by
    rw [mul_pow,← pow_mul,← pow_mul]
    calc
      _ ≤ a^(2*n+2) * b^(3*n-4) := by
        exact mul_le_mul (pow_le_pow_right₀ ha (by omega))
          (pow_le_pow_right₀ hb (by omega)) (by positivity) (by positivity)
      _ = a^(2*n) * (a^2 * b^(3*n-4)) := by rw [pow_add,mul_assoc]
      _ ≤ a^(2*n) * (b^4 * b^(3*n-4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ab (by positivity))
          (by positivity)
      _ = (a^2*b^3)^n := by
        rw [← pow_add,show 4+(3*n-4)=3*n by omega,mul_pow,pow_mul,pow_mul]
      _ ≤ (c^4)^n := pow_le_pow_left₀ (by positivity) d _
      _ = (c^n)^4 := by rw [← pow_mul,mul_comm, pow_mul]
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (show 0 ≤ c^n by positivity) p

theorem strict_upper (n : ℕ) :
    (maxStableMatchings n : ℚ) ≤ (581/200 : ℚ)^n := by
  by_cases hn : 2 ≤ n
  · have h : ∀ q : Profile n, (numStableMatchings q : ℚ) ≤ (581/200 : ℚ)^n :=
      fun q => (generating_bound q hn).trans (elementary n hn)
    unfold maxStableMatchings
    obtain ⟨q,_,eq⟩ := exists_mem_eq_sup (univ : Finset (Profile n)) univ_nonempty numStableMatchings
    rw [eq]
    exact h q
  · have h : (maxStableMatchings n : ℚ) ≤ n.factorial :=
      by exact_mod_cast SmallCases.factorial_upper n
    exact h.trans (by have := not_le.mp hn; interval_cases n <;> norm_num)

#print axioms from_ratio
#print axioms generating_bound
#print axioms strict_upper
end
end IrvingLeather.RankHistory
