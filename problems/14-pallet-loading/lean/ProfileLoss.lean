import ProfileNine

/-! Two false splits at each of t consecutive totals on 9 by 12t.
The two strip constructions depend only on l modulo 9. -/

namespace PalletLoading.Support.Sampling.Profile.Nine
open Finset Progression

variable {t k l x y : ℕ}

/-- Parameterizing a split by its total and vertical count makes the
two exceptional counts explicit. -/
def Miss (t k l : ℕ) :=
  8*t≤k+l ∧ k+l<9*t ∧
    (l=9*(k+l-8*t)+3 ∨ l=9*(k+l-8*t)+4)

private theorem passed (h : Miss t k l) : Pass t k l := by
  unfold Miss at h
  unfold Pass
  omega

private theorem no_fit (h : Miss t k l) (f : Fit t k l x y) : False := by
  unfold Miss at h
  unfold Fit at f
  rcases h with ⟨lo,hi,e|e⟩
  · have xb : 3*(k+l-8*t)+1≤x := by omega
    have yb : 3*(k+l-8*t)+1≤y := by omega
    have a : (12*t-x*4)/3+2≤4*(t-(k+l-8*t)) := by omega
    have b : (12*t-y*4)/3+2≤4*(t-(k+l-8*t)) := by omega
    omega
  · have xb : 3*(k+l-8*t)+1≤x := by omega
    have yb : 3*(k+l-8*t)+1≤y := by omega
    have a : (12*t-x*4)/3+2≤4*(t-(k+l-8*t)) := by omega
    have b : (12*t-y*4)/3+2≤4*(t-(k+l-8*t)) := by omega
    rcases le_total x y with left|right
    · have yb' : 3*(k+l-8*t)+2≤y := by omega
      have b' : (12*t-y*4)/3+3≤4*(t-(k+l-8*t)) := by omega
      omega
    · have xb' : 3*(k+l-8*t)+2≤x := by omega
      have a' : (12*t-x*4)/3+3≤4*(t-(k+l-8*t)) := by omega
      omega

private theorem residue (l : ℕ) : ∃ u : ℕ, l=9*u ∨ l=9*u+1 ∨ l=9*u+2 ∨
    l=9*u+3 ∨ l=9*u+4 ∨ l=9*u+5 ∨ l=9*u+6 ∨ l=9*u+7 ∨ l=9*u+8 := by
  exact ⟨l/9,by omega⟩

private theorem construction (h : Pass t k l) (good : ¬Miss t k l) :
    ∃ x y, Fit t k l x y := by
  have left := h.1
  unfold Miss at good
  obtain ⟨u,e|e|e|e|e|e|e|e|e⟩ := residue l
  · exact ⟨3*u,3*u,by unfold Fit; omega⟩
  · exact ⟨3*u,3*u+1,by unfold Fit; omega⟩
  · exact ⟨3*u,3*u+2,by unfold Fit; omega⟩
  · exact ⟨3*u+1,3*u+1,by unfold Fit; omega⟩
  · exact ⟨3*u+1,3*u+2,by unfold Fit; omega⟩
  · exact ⟨3*u+2,3*u+2,by unfold Fit; omega⟩
  · exact ⟨3*u+2,3*u+2,by unfold Fit; omega⟩
  · exact ⟨3*u+2,3*u+3,by unfold Fit; omega⟩
  · exact ⟨3*u+3,3*u+3,by unfold Fit; omega⟩

theorem gap :
    (Sampled t k l ∧ ¬RealSplit 9 (12*t) 3 4 k l) ↔ Miss t k l := by
  rw [sampled,feasible]
  constructor
  · rintro ⟨pass,no⟩
    exact Classical.byContradiction fun h => no (construction pass h)
  · exact fun h => ⟨passed h,fun ⟨_,_,f⟩ => no_fit h f⟩

noncomputable def false_splits (t n : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter fun l =>
    Sampled t (n-l) l ∧ ¬RealSplit 9 (12*t) 3 4 (n-l) l

theorem exceptional (t n : ℕ) :
    false_splits t n =
    if 8*t≤n ∧ n<9*t then {9*(n-8*t)+3,9*(n-8*t)+4} else ∅ := by
  classical
  ext l
  simp only [false_splits,mem_filter,mem_range,gap,Miss]
  split
  · simp only [mem_insert,mem_singleton]
    omega
  · simp only [not_mem_empty,iff_false]
    omega

theorem number (t n : ℕ) :
    (false_splits t n).card=if 8*t≤n ∧ n<9*t then 2 else 0 := by
  rw [exceptional]
  split
  · have ne : 9*(n-8*t)+3≠9*(n-8*t)+4 := by omega
    simp [ne]
  · rfl

#print axioms gap
#print axioms exceptional
#print axioms number
end PalletLoading.Support.Sampling.Profile.Nine
