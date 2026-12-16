import ValuationCases

/-! Normalize a pair without changing its ordinary lag equations,
then put its two masks in the numerical order used in the search. -/

open Polynomial Golay GolaySelector FromGolay ReciprocalSelector HalfDescent
open BinaryFactors ValuationCases

namespace NormalizedPair
noncomputable section
set_option maxHeartbeats 2400000
local notation "F" => ZMod 2

structure Pair (n : ℕ) (r s : Row) : Prop where
  first : binary n r
  second : binary n s
  lags : complementary n r s

variable {r s : Row} {n : ℕ}

theorem Pair.swap (h : Pair n r s) : Pair n s r := by
  refine ⟨h.second,h.first,?_⟩
  intro k hk hn
  rw [add_comm]
  exact h.lags k hk hn

theorem Pair.neg (h : Pair n r s) : Pair n r (fun i => -s i) := by
  refine ⟨h.first,?_,?_⟩
  · intro i hi
    rcases h.second i hi with a|a <;> simp [a]
  · intro k hk hn
    simpa only [corr, neg_mul_neg] using h.lags k hk hn

theorem Pair.rev (h : Pair n r s) : Pair n r (FromGolay.reflect n s) := by
  refine ⟨h.first,?_,?_⟩
  · intro i hi
    simp only [FromGolay.reflect,intReverse,if_pos (show i≤n-1 by omega)]
    exact h.second _ (by omega)
  · intro k hk hn
    rw [corr_reflect]
    exact h.lags k hk hn

theorem orient_origin (hn : 1<n) (h : Pair n r s) (eq : r 0=s 0) :
    ∃ a b, Pair n a b ∧ a 0=b 0 ∧ a 0=b (n-1) := by
  by_cases w : r 0=s (n-1)
  · exact ⟨r,s,h,eq,w⟩
  · have opp := (mirror_agreement n hn r s h.first h.second h.lags 0 (by omega)).mp eq
    refine ⟨s,r,h.swap,eq.symm,?_⟩
    rw [←eq]
    rcases h.first 0 (by omega) with a|a <;>
      rcases h.first (n-1) (by omega) with b|b <;>
      rcases h.second (n-1) (by omega) with c|c <;> simp_all

theorem normalize (hn : 1<n) (h : Pair n r s) :
    ∃ a b, Pair n a b ∧ a 0=b 0 ∧ a 0=b (n-1) := by
  by_cases eq : r 0=s 0
  · exact orient_origin hn h eq
  · apply orient_origin hn h.neg
    rcases h.first 0 (by omega) with a|a <;>
      rcases h.second 0 (by omega) with b|b <;> simp_all

abbrev A (n : ℕ) (r s : Row) : F[X] := Low n (agree n r s)
abbrev B (n : ℕ) (r s : Row) : F[X] := A n r (FromGolay.reflect n s)

theorem reflect_twice (n : ℕ) (r s : Row) :
    B n r (FromGolay.reflect n s)=A n r s := by
  unfold B A
  congr 1
  funext i
  by_cases hi : i<n
  · have lk : i≤n-1 := by omega
    have hk : n-1-i≤n-1 := by omega
    simp only [agree,FromGolay.reflect,intReverse,if_pos lk,if_pos hk,show n-1-(n-1-i)=i by omega]
  · simp [agree,hi]

theorem Pair.normalized164 (h : Pair 164 r s) :
    ∃ x y, Pair 164 x y ∧ x 0=y 0 ∧ x 0=y 163 ∧
      Oriented (A 164 x y) (B 164 x y) := by
  obtain ⟨x,y,g,b,c⟩ := normalize (by decide) h
  rcases oriented x y g.first g.second g.lags with hxy|hyx
  · exact ⟨x,y,g,b,c,hxy⟩
  · refine ⟨x,FromGolay.reflect 164 y,g.rev,?_,?_,?_⟩
    · simpa [FromGolay.reflect,intReverse] using c
    · simpa [FromGolay.reflect,intReverse] using b
    · rw [reflect_twice]
      exact hyx

theorem mirror (hn : 1<n) (h : Pair n r s) :
    A n r s + Polynomial.reflect (n-1) (A n r s) = Full n := by
  ext i
  rw [coeff_add,coeff_reflect]
  by_cases hi : i<n
  · rw [revAt_le (show i≤n-1 by omega)]
    have hi' : n-1-i<n := by omega
    have opp := mirror_agreement n hn r s h.first h.second h.lags i hi
    by_cases q : r i=s i
    · simp [A,Low,Full,mask_coeff,agree,unitRow,hi,hi',q,opp.mp q]
    · have p : r (n-1-i)=s (n-1-i) := by by_contra e; exact q (opp.mpr e)
      simp [A,Low,Full,mask_coeff,agree,unitRow,hi,hi',q,p]
  · simp [A,Low,Full,mask_coeff,unitRow,hi,revAt,show ¬i≤n-1 by omega]

theorem degree (hn : 1<n) (h : Pair n r s) (h0 : r 0=s 0) :
    (A n r s).natDegree < n-1 := by
  have ne := (mirror_agreement n hn r s h.first h.second h.lags 0 (by omega)).mp h0
  rw [Nat.sub_zero] at ne
  have hl : (A n r s).natDegree ≤ n-2 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    by_cases k : i<n
    · rw [show i=n-1 by omega]
      simp [A,Low,mask_coeff,agree,ne]
    · simp [A,Low,mask_coeff,k]
  omega

theorem constant_bit (hn : 0<n) (h0 : r 0=s 0) :
    (A n r s).coeff 0=1 := by simp [A,Low,mask_coeff,agree,h0,hn]

#print axioms Pair.normalized164
#print axioms mirror
#print axioms degree
end
end NormalizedPair
