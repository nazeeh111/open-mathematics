import StairAll
import StairExact

/-! The first possible remainder outside the seven-grid theorem.
In this family the three exact thresholds have period nine as
functions of the vertical count. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs.Four
open Fifteen Progression

def debt (j : ℕ) := 3*(j/3)+j%3+sampleFee 3 (j/3) (j%3)
def totalCost (q j : ℕ) := 3*(j/3)+j%3+fee 3 q (j/3) (j%3)
def sliceCost (j : ℕ) := 3*(j/3)+j%3+cutFee 3 (j/3) (j%3)

theorem table :
    (List.range 9).map debt=[0,2,3,3,4,6,6,7,8] ∧
    (List.range 9).map (totalCost 0)=[0,2,3,4,5,6,6,7,8] ∧
    (List.range 9).map (totalCost 1)=[0,2,3,3,5,6,6,7,8] ∧
    (List.range 9).map sliceCost=[0,2,3,4,5,6,6,7,8] ∧
    (∀ q j, 0<q → j<9 → totalCost q j=totalCost 1 j) := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro q j pos small
  unfold totalCost fee bit
  split <;> omega

variable {g q k j : ℕ}

theorem profile (hg : 0<g) (hj : j<9) (cap : 9*q+j≤9*g) :
    let a := 2*g+1
    let b := 3*g+1
    let W := 3*g*a
    let H := 3*b+a
    let l := 9*q+j
    (Sampled 3 g k l ↔ k+8*q+debt j≤10*g) ∧
    (RealSplit W H a b k l ↔ k+8*q+totalCost q j≤10*g) ∧
    (Guillotine W H a b k l ↔ k+8*q+sliceCost j≤10*g) := by
  have a : Scale 3 g := ⟨by decide,hg⟩
  have eq : vertical 3 q (j/3)+j%3=9*q+j := by unfold vertical peak; omega
  have p : Quota 3 g q (j/3) (j%3) :=
    Quota.of_split a (by omega) (by omega) (by rw [eq]; omega)
  have value : horizontal 3 g q (j/3)+8*q+3*(j/3)=10*g := by
    have := p.count
    omega
  change (Sampled 3 g k (9*q+j) ↔ _) ∧
    (RealSplit (width 3 g) (board 3 g) (short 3 g) (long 3 g) k (9*q+j) ↔ _) ∧
    (Guillotine (width 3 g) (board 3 g) (short 3 g) (long 3 g) k (9*q+j) ↔ _)
  rw [← eq,p.charge,p.real,p.guillotine]
  unfold debt totalCost sliceCost sampleFee
  omega

theorem forced (hg : 0<g) (hj : j<9) (cap : 9*q+j≤9*g) :
    (RealSplit (width 3 g) (board 3 g) (short 3 g) (long 3 g) k (9*q+j) ∧
      ¬Guillotine (width 3 g) (board 3 g) (short 3 g) (long 3 g) k (9*q+j)) ↔
      j=3 ∧ 0<q ∧ k+8*q+3=10*g := by
  have t := profile (k:=k) hg hj cap
  have h : RealSplit (width 3 g) (board 3 g) (short 3 g) (long 3 g) k (9*q+j)
      ↔ k+8*q+totalCost q j≤10*g := t.2.1
  have u : Guillotine (width 3 g) (board 3 g) (short 3 g) (long 3 g) k (9*q+j)
      ↔ k+8*q+sliceCost j≤10*g := t.2.2
  rw [h,u]
  unfold totalCost sliceCost fee cutFee bit
  split <;> omega

theorem minimum (hg : 0<g) (hj : j<9) (cap : 9*q+j≤9*g)
    (p : RealSplit (width 3 g) (board 3 g) (short 3 g) (long 3 g) k (9*q+j))
    (no : ¬Guillotine (width 3 g) (board 3 g) (short 3 g) (long 3 g) k (9*q+j)) :
    Minimum (width 3 g) (board 3 g) (short 3 g) (long 3 g) k (9*q+j) 11 := by
  obtain ⟨z,pos,count⟩ := (forced hg hj cap).mp ⟨p,no⟩
  subst j
  have a : Parameters 3 g q 1 :=
    ⟨⟨by decide,hg⟩,by decide,by decide,by omega⟩
  have x : k=horizontal 3 g q 1 := by rw [a.count.1]; omega
  have y : 9*q+3=vertical 3 q 1 := by unfold vertical peak; omega
  rw [x,y]
  exact a.minimum pos

#print axioms table
#print axioms profile
#print axioms forced
#print axioms minimum
end PalletLoading.Support.Sampling.Profile.Stairs.Four
