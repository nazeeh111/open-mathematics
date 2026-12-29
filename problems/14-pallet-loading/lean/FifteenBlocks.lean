import FifteenSample
import FifteenRealCuts
import ProfileNarrow
import ProfileMinusCost

/-! Guillotine lower bounds. The remainder block has only three
vertical counts, each between zero and two. All complete blocks
use the same ten-vertical or all-horizontal pattern. -/

namespace PalletLoading.Support.Sampling.Profile.Fifteen
open Finset Progression

variable {g q j k l : ℕ}

def cut_debt (j : ℕ) := debt j + if j=3 ∨ j=5 then 1 else 0
def pack_debt (q j : ℕ) := debt j + if j=3 ∨ (j=5 ∧ q=0) then 1 else 0

private theorem block (x y z : ℕ) (data :
    x≤z ∧ y≤z ∧ z≤2 ∧ l+z≤2*(x+y+z) ∧
    k≤spare 13 3 5 x+spare 13 3 5 y+spare 13 3 5 z) :
    Cuts 3 5 15 13 k l := by
  have d : OneLess 15 3 5 3 5 2 := by
    refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,rfl⟩
    intro i j fit
    omega
  let u (i : Fin 3) := if i.val=0 then x else if i.val=1 then y else z
  have feasible : RealSplit 15 13 3 5 k l := by
    apply d.capped.mpr
    refine ⟨z,by omega,by omega,u,?_,?_,?_⟩
    · intro i
      unfold u
      split
      · exact data.1
      · split
        · exact data.2.1
        · exact le_rfl
    · rw [Fin.sum_univ_three]
      exact data.2.2.2.1
    · rw [Fin.sum_univ_three]
      exact data.2.2.2.2
  obtain ⟨_,_,plan⟩ := d.seven.mp feasible
  exact Cuts.of_grid plan

theorem small_block (hj : j≤10) : Cuts 3 5 15 13 (12-cut_debt j) j := by
  have options : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 :=
    by omega
  rcases options with e|e|e|e|e|e|e|e|e|e|e <;> subst j
  · exact block 0 0 0 (by decide)
  · exact block 0 0 1 (by decide)
  · exact block 0 0 2 (by decide)
  · exact block 0 1 1 (by decide)
  · exact block 0 1 2 (by decide)
  · exact block 0 2 2 (by decide)
  · exact block 0 2 2 (by decide)
  · exact block 1 2 2 (by decide)
  · exact block 1 2 2 (by decide)
  · exact block 2 2 2 (by decide)
  · exact block 2 2 2 (by decide)

theorem slicing (hj : j<10) (cap : 10*q+j≤10*g)
    (bound : k+9*q+cut_debt j≤12*g) : Guillotine (15*g) 13 3 5 k (10*q+j) := by
  rw [guillotine_iff]
  have perfect : Cuts 3 5 15 13 3 10 := small_block (j:=10) (by decide)
  have horizontal : Cuts 3 5 15 13 12 0 := small_block (j:=0) (by decide)
  by_cases same : q=g
  · exact ((perfect.across q).pad (by omega : q*15≤15*g) le_rfl).keep (by omega) (by omega)
  let r := g-q-1
  have amount : q+1+r=g := by unfold r; omega
  have layout := ((perfect.across q).beside (small_block hj.le)).beside (horizontal.across r)
  exact (layout.pad (by omega : q*15+15+r*15≤15*g) le_rfl).keep (by omega) (by omega)

#print axioms small_block
#print axioms slicing
end PalletLoading.Support.Sampling.Profile.Fifteen
