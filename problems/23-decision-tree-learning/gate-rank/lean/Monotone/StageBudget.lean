import Monotone.PriceScan

/-! An increasing list of entered intervals may skip many scales.
Only ordinary cheap questions earn credit for an extra scan. -/
namespace CubeTree.StageBudget
open Finset
variable {I : Type}

def spaced : List ℕ → Prop
  | [] => True
  | q :: qs => spaced qs ∧ ∀ k ∈ qs, 2*k ≤ q

/-- Entered scales in reverse chronological order. -/
theorem geometric (s : List ℕ) (Q : ℕ) (space : spaced s)
    (cap : ∀ q ∈ s, q ≤ Q) : s.sum ≤ 2*Q := by
  induction s generalizing Q with
  | nil => simp
  | cons q qs prev =>
    obtain ⟨ok,skip⟩ := space
    have h := prev (q/2) ok (fun k hk => by have := skip _ hk; omega)
    have hq := cap q (List.mem_cons_self ..)
    rw [List.sum_cons]
    omega

theorem spending (s : List ℕ) (Q A : ℕ) (cost : ℕ → ℕ) (space : spaced s)
    (cap : ∀ q ∈ s, q ≤ Q) (paid : ∀ q ∈ s, cost q ≤ A*q) :
    (s.map cost).sum ≤ 2*A*Q := by
  have total (u : List ℕ) (sub : ∀ q ∈ u, q ∈ s) :
      (u.map cost).sum ≤ A*u.sum := by
    induction u with
    | nil => simp
    | cons q qs prev =>
      rw [List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (paid q (sub _ (by simp))) (prev (by
        intro k h
        exact sub k (by simp [h])))
  exact (total s (fun _ h => h)).trans
    ((Nat.mul_le_mul_left A (geometric s Q space cap)).trans_eq (by ring))

theorem inflated (Q A c extra : ℕ) (P : Finset I) (K a : I → ℕ)
    (earn : Q = ∑ i ∈ P, a i) (paid : extra ≤ 2*A*c*Q) :
    (∑ i ∈ P, K i) + extra ≤ ∑ i ∈ P, (K i + 2*A*c*a i) := by
  rw [sum_add_distrib, ← mul_sum, ← earn]
  exact Nat.add_le_add_left paid _

/-- Integer prices from a ceiling and a cap. -/
theorem certificate (K w c T : ℕ) (scale : 0 < c)
    (prior : w < T → K ≤ c*w) : min T ((K+c-1)/c) ≤ w := by
  rcases le_total T w with h|h
  · exact (min_le_left _ _).trans h
  by_cases i : w < T
  · have e := prior i
    refine (min_le_right _ _).trans ?_
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul scale).mpr
    rw [Nat.succ_mul,Nat.mul_comm w]
    omega
  omega

theorem covers (K c T : ℕ) (scale : 0 < c) (cheap : K < c*T) :
    K ≤ c*min T ((K+c-1)/c) := by
  rcases le_total T ((K+c-1)/c) with a|a
  · rw [min_eq_left a]
    exact cheap.le
  rw [min_eq_right a]
  have h := Nat.mod_lt (K+c-1) scale
  have e := Nat.mod_add_div (K+c-1) c
  omega

theorem costly (K c T : ℕ) (scale : 0 < c) (dear : c*T ≤ K) :
    min T ((K+c-1)/c) = T := by
  apply min_eq_left
  rw [Nat.le_div_iff_mul_le scale, Nat.mul_comm T]
  omega

theorem slack {K A c w a s : ℚ} (nonneg : 0 ≤ c) (size : 1 ≤ w)
    (price : a ≤ w) (large : 0 ≤ A)
    (bump : (1+2*A)*c ≤ 12*s) (fee : K ≤ c*a) :
    K + 2*A*c*a ≤ 16*s*w-4*s := by
  have h := mul_nonneg (show 0 ≤ 1+2*A by linarith) nonneg
  have z := mul_nonneg (show 0 ≤ s by linarith) (sub_nonneg.mpr size)
  linarith [mul_le_mul_of_nonneg_left price h, mul_le_mul_of_nonneg_right bump
    (show 0 ≤ w by linarith)]

/-- The sum giving the exponent for the stored subsets. -/
theorem exponent (m : ℕ) :
    (∑ j ∈ range (m+1), 2^j*(1+(m-j))) + m + 3 = 4*2^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (∑ j ∈ range (m+1), 2^j*(1+(m+1-j))) =
        (∑ j ∈ range (m+1), 2^j*(1+(m-j))) + (∑ j ∈ range (m+1), 2^j) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have a := mem_range.mp hj
      rw [show 1+(m+1-j) = (1+(m-j))+1 by omega,Nat.mul_add,Nat.mul_one]
    have g : ∀ n : ℕ, (∑ j ∈ range n, (2:ℕ)^j) + 1 = 2^n := by
      intro n
      induction n with
      | zero => simp
      | succ n prev =>
        rw [sum_range_succ,pow_succ]
        omega
    rw [sum_range_succ,h,Nat.sub_self,Nat.add_zero,Nat.mul_one,pow_succ]
    have b := g (m+1)
    rw [pow_succ] at b
    omega

end CubeTree.StageBudget
