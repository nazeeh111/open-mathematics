import StairChart
import StairBound
import StairReal
import FifteenClassify

/-! The exceptional 15g by 13 splits require exactly eight rectangular
grids. The lower bound includes arbitrary real origins for every grid. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open AxisChange Fifteen

variable {g q k l d n : ℕ}

private theorem pair (room : q<g) (eq : k+9*q+5=12*g) :
    Threshold (15*g) 2 5 3 k (10*q+5) (3*g-3*q-2) (5*q+2) (5*q+3) := by
  constructor <;> omega

theorem eight_minimum (pos : 0<q) (room : q<g) (eq : k+9*q+5=12*g) :
    Minimum (15*g) 13 3 5 k (10*q+5) 8 := by
  refine ⟨grids_iff.mpr (eight pos room eq),?_⟩
  intro n h
  obtain ⟨_,z⟩ := grids_iff.mp h
  have y : FitsInto 13 5 3 (height 2) (2+1) 2 := by
    intro i j fit
    unfold height
    omega
  obtain ⟨_,_,_,data⟩ := trace (by decide) (by decide)
    (show FitsInto (15*g) 5 3 (15*g) 5 3 from fun _ _ h => h) y z
  exact (pair room eq).minimum data

theorem eight_scaled (pos : 0<q) (room : q<g) (eq : k+9*q+5=12*g) (hd : 3*g<d) :
    Minimum (15*g*d+3*g) (13*d+2) (3*d) (5*d+1) k (10*q+5) 8 := by
  obtain ⟨_,plan⟩ := eight pos room eq
  refine ⟨grids_iff.mpr (scaled_grids d plan),?_⟩
  intro n ok
  obtain ⟨_,z⟩ := grids_iff.mp ok
  have w : up d (15*g)=15*g*d+3*g := by unfold up; omega
  have h : up d 13=13*d+2 := rfl
  rw [← w,← h] at z
  have old := (inward (by omega : 0<d)).layout z
  rw [undo (by omega : 15*g/5<d),undo (by omega : 13/5<d)] at old
  exact (eight_minimum pos room eq).2 n (grids_iff.mpr ⟨_,old⟩)

theorem all_crossings (hg : 0<g) (member : (k,l) ∈ crossings g) :
    Minimum (15*g) 13 3 5 k l 8 ∧ ∀ d, 3*g<d →
      Minimum (15*g*d+3*g) (13*d+2) (3*d) (5*d+1) k l 8 := by
  obtain ⟨q,j,hj,el⟩ : ∃ q j : ℕ, j<10 ∧ l=10*q+j :=
    ⟨l/10,l%10,by omega,(Nat.div_add_mod l 10).symm⟩
  subst l
  obtain ⟨pos,lt,e,cost⟩ := (forced hg hj).mp ((crossings_iff hg).mp member)
  subst j
  exact ⟨eight_minimum pos lt cost,fun _ hd => eight_scaled pos lt cost hd⟩

theorem first_eight :
    Minimum 30 13 3 5 10 15 8 ∧ Minimum 216 93 21 36 10 15 8 := by
  have p := all_crossings (g:=2) (k:=10) (l:=15) (by decide) (by decide)
  exact ⟨p.1,p.2 7 (by decide)⟩

#print axioms eight_minimum
#print axioms eight_scaled
#print axioms all_crossings
#print axioms first_eight
end PalletLoading.Support.Sampling.Profile.Stairs
