import StairGrowth

/-! A field-length bound for the five records. Charge one orientation
bit and seven signed integers per record. Each integer uses one sign
bit, a unary magnitude-length prefix with a zero terminator, and the
binary magnitude. The five-record list has fixed arity. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Finset Progression Stairs Fifteen

def word (x : ℤ) := 2*digits x.natAbs+2

def Run.bits (r : Run) :=
  1+word r.times+word r.rows+word r.x.c+word r.x.slope+word r.y+word r.cols.c+word r.cols.slope

variable {m W H a b k l : ℕ} {r : Run}

private theorem charge {x : ℤ} (h : x.natAbs≤m) (pos : 0<m) : word x≤2*digits m+2 := by
  unfold word
  have small : x.natAbs<2^(digits m) :=
    h.trans_lt ((Nat.log2_lt pos.ne').mp (Nat.lt_succ_self _))
  rcases eq_zero_or_pos x.natAbs with zero|high
  · rw [zero,digits,digits,Nat.log2_zero]
    omega
  · have low : digits x.natAbs≤digits m := (Nat.log2_lt high.ne').mpr small
    omega

theorem Run.bits_bound (h : r.Bounded W H) :
    r.bits≤1+3*(2*digits H+2)+4*(2*digits W+2) := by
  unfold Run.Bounded at h
  have w : 0<W := by omega
  have v : 0<H := by omega
  have t := charge (by omega : (r.times:ℤ).natAbs≤H) v
  have u := charge (by omega : (r.rows:ℤ).natAbs≤H) v
  have x := charge (by omega : r.x.c.natAbs≤W) w
  have dx := charge (by omega : r.x.slope.natAbs≤W) w
  have y := charge (by omega : r.y.natAbs≤H) v
  have c := charge (by omega : r.cols.c.natAbs≤W) w
  have dc := charge (by omega : r.cols.slope.natAbs≤W) w
  unfold Run.bits
  omega

theorem five_bits {R : Fin 5 → Run} (h : ∀ i, (R i).Bounded W H) :
    (∑ i, (R i).bits)≤40*inputSize W H a b k l+75 := by
  have sum : (∑ i, (R i).bits)≤∑ _i : Fin 5, (1+3*(2*digits H+2)+4*(2*digits W+2)) :=
    sum_le_sum fun i _ => Run.bits_bound (h i)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at sum
  unfold inputSize
  omega

/-- A polynomial of the input length can simultaneously underestimate
the necessary grid count and the loss of horizontal tiles under full
cuts. The certified witness has linear field length. -/
theorem separation (C u threshold : ℕ) :
    ∃ W H a b k l M : ℕ,
      let N := inputSize W H a b k l
      0<a ∧ a<b ∧ b≤W ∧ b≤H ∧ 0<k ∧ 0<l ∧ threshold<N ∧
      (∃ R : Fin 5 → Run, (∑ i, (R i).bits)≤40*N+75 ∧
        check W H a b k l R=true ∧ (∑ i, (R i).times)=M) ∧
      C*N^u<M ∧ Minimum W H a b k l M ∧
      (∀ K, RealSplit W H a b K l ↔ K≤k) ∧
      Guillotine W H a b 0 l ∧
      (∀ K, Guillotine W H a b K l → K+C*N^u<k) ∧
      (∀ t, RealPacks W H a b t ↔ t≤k+l+1) := by
  obtain ⟨W,H,a,b,k,l,M,ha,ab,x,y,hk,hl,n,⟨R,bounds,ok,num⟩,rest⟩ :=
    no_polynomial C u threshold
  exact ⟨W,H,a,b,k,l,M,ha,ab,x,y,hk,hl,n,⟨R,five_bits bounds,ok,num⟩,rest⟩

#print axioms Run.bits_bound
#print axioms five_bits
#print axioms separation
end PalletLoading.Support.Sampling.Profile.Runs
