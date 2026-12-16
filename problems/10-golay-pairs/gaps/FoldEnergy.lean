import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Squared sums in residue classes from the nonwrapping lags. -/
namespace GapFold
open Finset
set_option maxHeartbeats 4000000

abbrev Word := ℕ → ℤ

def corr (u : Word) (n d : ℕ) : ℤ :=
  ∑ i ∈ range (n-d), u i * u (i+d)

def fold (u : Word) (n p r : ℕ) : ℤ :=
  ∑ i ∈ range n, if i%p=r then u i else 0

def weight (p d : ℕ) : ℤ :=
  if d=0 then 1 else if d%p=0 then 2 else 0

theorem step (u : Word) (p n : ℕ) (hp : 0<p) :
    (∑ r ∈ range p, fold u (n+1) p r ^ 2)=
      (∑ r ∈ range p, fold u n p r ^ 2) + 2 * fold u n p (n%p) * u n + u n ^ 2 := by
  have point (r : ℕ) :
      fold u (n+1) p r ^ 2 = fold u n p r ^ 2 +
      if n%p=r then 2*fold u n p (n%p)*u n+u n^2 else 0 := by
    unfold fold
    rw [sum_range_succ]
    split
    · subst r;ring
    · ring
  simp_rw [point]
  rw [sum_add_distrib,sum_ite_eq,if_pos (mem_range.mpr (Nat.mod_lt n hp)),add_assoc]

theorem match_mod {n i : ℕ} (p : ℕ) (h : i≤n) :
    (n-i)%p=0 ↔ i%p=n%p := by
  change (n-i)%p=0 ↔ Nat.ModEq p i n
  constructor
  · intro e
    have v : Nat.ModEq p (n-i) 0 := by rw [Nat.ModEq,e,Nat.zero_mod]
    have u := v.add_left i
    rw [Nat.add_sub_of_le h,add_zero] at u
    exact u.symm
  · intro e
    have v : Nat.ModEq p (i+(n-i)) (i+0) := by rw [Nat.add_sub_of_le h,add_zero]; exact e.symm
    have u:=Nat.ModEq.add_left_cancel' i v
    rwa [Nat.ModEq,Nat.zero_mod] at u

private theorem cross (u : Word) (p n : ℕ) :
    (∑ d ∈ range (n+1), weight p d * (u (n-d)*u n))=
      2*fold u n p (n%p)*u n+u n^2 := by
  rw [←sum_range_reflect (fun d => weight p d * (u (n-d)*u n))]
  rw [sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,Nat.sub_zero]
  have h : (∑ j ∈ range n, weight p (n-j) * (u (n-(n-j))*u n)) =
      2*fold u n p (n%p)*u n := by
    rw [fold,mul_sum,sum_mul]
    apply sum_congr rfl
    intro i hi
    simp only [mem_range] at hi
    rw [show n-(n-i)=i by omega,weight,if_neg (by omega)]
    simp only [match_mod p (show i≤n by omega)]
    split <;> ring
  rw [h,weight,if_pos rfl];ring

theorem energy (u : Word) (p n : ℕ) (hp : 0<p) :
    (∑ r ∈ range p, fold u n p r ^ 2) =
    ∑ d ∈ range n, weight p d * corr u n d := by
  induction n with
  | zero => simp [fold]
  | succ n ih =>
    have d (j : ℕ) (hj : j<n+1) : corr u (n+1) j=corr u n j+u (n-j)*u n := by
      rw [corr,corr,show n+1-j=n-j+1 by omega,sum_range_succ,Nat.sub_add_cancel (by omega)]
    have z : (∑ j ∈ range (n+1), weight p j * corr u (n+1) j) =
        ∑ j ∈ range (n+1), (weight p j * corr u n j+weight p j*(u (n-j)*u n)) :=
      sum_congr rfl (fun j hj => by rw [d j (mem_range.mp hj),mul_add])
    rw [step u p n hp,ih,z,sum_add_distrib,cross,sum_range_succ (fun j => weight p j * corr u n j)]
    simp only [show corr u n n=0 by simp [corr],mul_zero,add_zero,add_assoc]

theorem pair (u v : Word) (p n : ℕ) (hp : 0<p) (hn : 0<n)
    (lags : ∀ d, 0<d → d<n → corr u n d+corr v n d=0) :
    (∑ r ∈ range p, fold u n p r ^ 2) + (∑ r ∈ range p, fold v n p r ^ 2) =
    corr u n 0+corr v n 0 := by
  rw [energy _ _ _ hp,energy _ _ _ hp,←sum_add_distrib,sum_eq_single_of_mem 0 (mem_range.mpr hn)]
  · rw [weight,if_pos rfl,one_mul,one_mul]
  · intro d h ne
    rw [←mul_add,lags d (by omega) (mem_range.mp h),mul_zero]

#print axioms pair
end GapFold
