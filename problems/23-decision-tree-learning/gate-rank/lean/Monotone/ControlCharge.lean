import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! The nominal price of index j is the least positive b with j ≤ 6·2^(b-1).
There are at most six positions of price one and at most 6·2^i positions of
price i+2. The recurrence counts extensions at the end of a history. -/
namespace CubeTree.Orient
open Finset

def tailCount (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 => N p + 2 * tailCount N p

theorem tailSum (N : ℕ → ℕ) (p : ℕ) :
    tailCount N p = ∑ j ∈ range p, 2^(p-1-j)*N j := by
  induction p with
  | zero => simp [tailCount]
  | succ p ih =>
    rw [tailCount, ih, sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_mul, add_comm, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    have lt := mem_range.mp hj
    rw [← mul_assoc, mul_comm 2, ← pow_succ]
    congr 2
    omega

theorem histories {N : ℕ → ℕ} (root : N 0 ≤ 1)
    (branch : ∀ p, N (p+1) ≤ 6*N p + 6*tailCount N p) (p : ℕ) :
    N p ≤ 8^p ∧ 6*tailCount N p ≤ 8^p := by
  induction p with
  | zero => simp [tailCount,root]
  | succ p ih =>
    have prev := branch p
    rw [tailCount, pow_succ]
    omega

variable {I : Type} [DecidableEq I]

/-- In the maximizing section at the early stop, one completion on the
omitted controls preserves all other survivors in a single set X. -/
theorem early (J K S X : Finset I) (price q h : I → ℕ) (b cost top : ℕ)
    (part : K ⊆ J) (survive : S \ J ⊆ X)
    (remaining : Disjoint S K)
    (base : 1 ≤ b)
    (paid : cost ≤ b * ∑ i ∈ K, price i)
    (cap : ∀ i, h i ≤ price i)
    (prior : ∀ i, h i ≤ b * q i)
    (budget : (∑ i ∈ X, q i) ≤ top) :
    cost + (∑ i ∈ S, h i) ≤ b * ((∑ i ∈ J, price i) + top) := by
  have dec : S \ J ∪ (S ∩ J) = S := sdiff_union_inter S J
  have dc : Disjoint (S \ J) (S ∩ J) := by
    apply disjoint_left.mpr
    intro i a c
    exact (mem_sdiff.mp a).2 (mem_inter.mp c).2
  have decomp : (∑ i ∈ S, h i) =
      (∑ i ∈ S \ J, h i) + ∑ i ∈ S ∩ J, h i := by
    rw [← sum_union dc, dec]
  have one : (∑ i ∈ S \ J, h i) ≤ b*top := by
    calc
      _ ≤ ∑ i ∈ S \ J, b*q i := sum_le_sum (fun i _ => prior i)
      _ = b*(∑ i ∈ S \ J, q i) := (mul_sum _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left b (le_trans
        (sum_le_sum_of_subset_of_nonneg survive (fun _ _ _ => Nat.zero_le _)) budget)
  have sub : S ∩ J ⊆ J \ K := by
    intro i hi
    obtain ⟨a,c⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨c,disjoint_left.mp remaining a⟩
  have two : (∑ i ∈ S ∩ J, h i) ≤ b*∑ i ∈ J \ K, price i := by
    calc
      _ ≤ ∑ i ∈ S ∩ J, price i := sum_le_sum (fun i _ => cap i)
      _ ≤ ∑ i ∈ J \ K, price i := sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := Nat.le_mul_of_pos_left _ base
  have split : (∑ i ∈ J \ K, price i) + (∑ i ∈ K, price i) =
      ∑ i ∈ J, price i := sum_sdiff part
  rw [decomp, ← split, mul_add, mul_add]
  omega

theorem room {n a l : ℕ} (big : n ≤ a*(1+l)) (log : 1 ≤ l) :
    n ≤ 9*(32+2*a)*l := by
  nlinarith [Nat.mul_le_mul_left a log]

end CubeTree.Orient
