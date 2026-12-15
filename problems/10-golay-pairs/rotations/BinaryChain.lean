import Decomposition
import Mathlib.Tactic.NormNum

/-! Original binary aperiodic correlations. Normalization multiplies
each sign row by its own first coefficient. -/
namespace RationalGolay
open Finset
set_option maxHeartbeats 1200000
set_option Elab.async false
abbrev SignRow := ℕ → ℤ

def signs (n : ℕ) (x : SignRow) :=
  ∀ i : ℕ, i<n → x i=1 ∨ x i= -1

def corr (n k : ℕ) (x : SignRow) := ∑ i ∈ range (n-k), x i*x (i+k)

def pair (n : ℕ) (x y : SignRow) :=
  signs n x ∧ signs n y ∧ ∀ k, 0 < k → k<n → corr n k x+corr n k y=0

def normalize (n : ℕ) (x : SignRow) (i : ℕ) : ℚ :=
  if i<n then (x 0:ℚ)*x i else 0

def split (n : ℕ) (x y : SignRow) : Col := fun i =>
  ((normalize n x i+normalize n y i)/2,(normalize n x i-normalize n y i)/2)

variable {n : ℕ} {x y : SignRow}

lemma initial_norm (hn : 0<n) (sx : signs n x) : normalize n x 0=1 := by
  rcases sx 0 hn with eq|eq <;> simp [normalize,hn,eq]

lemma initial_split (hn : 0<n) (h : pair n x y) : start (split n x y) := by
  unfold start split
  rw [initial_norm hn h.1,initial_norm hn h.2.1]
  norm_num

lemma end_split (x y : SignRow) : finite n (split n x y) := by
  intro i hi
  simp [split,normalize,not_lt.mpr hi]

lemma norm_product (hn : 0<n) (sx : signs n x) (i j : ℕ)
    (hi : i<n) (hj : j<n) :
    normalize n x i*normalize n x j = ((x i*x j:ℤ):ℚ) := by
  rcases sx 0 hn with e|e <;> simp [normalize,hi,hj,e]

lemma correlated (hn : 0<n) (h : pair n x y) (k : ℕ) :
    (2:ℚ)*ac (split n x y) n k=((corr n k x+corr n k y:ℤ):ℚ) := by
  unfold ac corr
  rw [mul_sum,←sum_add_distrib,Int.cast_sum]
  symm
  trans ∑ i ∈ range (n-k), (2:ℚ)*dot (split n x y i) (split n x y (i+k))
  · apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [Int.cast_add,← norm_product hn h.1 i (i+k) (by omega) (by omega),
      ← norm_product hn h.2.1 i (i+k) (by omega) (by omega)]
    unfold dot split
    ring
  · apply sum_subset (range_mono (by omega))
    intro i _ hi
    rw [mem_range] at hi
    rw [end_split x y (i+k) (by omega)]
    simp [dot]

lemma zero_lag (sx : signs n x) : corr n 0 x=n := by
  unfold corr
  simp only [Nat.sub_zero,Nat.add_zero]
  trans ∑ _i ∈ range n, (1:ℤ)
  · apply sum_congr rfl
    intro i hi
    rcases sx i (mem_range.mp hi) with eq|eq <;> rw [eq] <;> decide
  · simp

theorem binary_chain (h : pair (n+1) x y) :
    ∃! L : List ℚ, L.length=n ∧ run L=split (n+1) x y ∧ cost L=((n+1:ℕ):ℚ) := by
  have hn:=Nat.succ_pos n
  have g : good (n+1) (split (n+1) x y) := by
    intro k hk
    have e:=correlated hn h k
    have kg : corr (n+1) k x + corr (n+1) k y=0 := by
      by_cases t : k<n+1
      · exact h.2.2 k hk t
      · simp [corr,show n+1-k=0 by omega]
    rw [kg,Int.cast_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (by decide)
  obtain ⟨L,len,e,c⟩ := decompose (initial_split hn h) (end_split x y) g
  have m:=correlated hn h 0
  rw [zero_lag h.1,zero_lag h.2.1,Int.cast_add,Int.cast_natCast,←two_mul] at m
  refine ⟨L,⟨len,e,c.trans (mul_left_cancel₀ (by decide : (2:ℚ)≠0) m)⟩,?_⟩
  rintro K ⟨kl,ke,_⟩
  exact run_unique (kl.trans len.symm) (ke.trans e.symm)

#print axioms correlated
#print axioms binary_chain
end RationalGolay
