import FifteenBlocks
import FifteenException
import FifteenRows
import FifteenSafe

/-! Exact classification of all splits on 15g by 13. The formulas
use 10q+j vertical tiles with 0≤j<10. Each horizontal count starts
at zero and is bounded by the displayed linear inequality. -/

namespace PalletLoading.Support.Sampling.Profile.Fifteen
open Progression

variable {g q j k l : ℕ}

theorem guillotine (hg : 0<g) (hj : j<10) :
    Guillotine (15*g) 13 3 5 k (10*q+j) ↔
      10*q+j≤10*g ∧ k+9*q+cut_debt j≤12*g := by
  refine ⟨fun cut => ?_,fun ⟨a,b⟩ => slicing hj a b⟩
  obtain ⟨cap,bound⟩ := necessary hg hj cut.sound
  refine ⟨cap,?_⟩
  unfold cut_debt
  split
  · rename_i e
    apply le_of_not_gt
    intro bad
    rcases e with e|e
    · subst j
      rw [show debt 3=3 by rfl] at bad bound
      exact exclude_three (by omega : k+9*q+3=12*g) cut.sound
    · subst j
      rw [show debt 5=5 by rfl] at bad bound
      exact exclude_five_cuts (by omega : k+9*q+5=12*g) cut
  · exact bound

theorem packing (hg : 0<g) (hj : j<10) :
    RealSplit (15*g) 13 3 5 k (10*q+j) ↔
      10*q+j≤10*g ∧ k+9*q+pack_debt q j≤12*g := by
  constructor
  · intro p
    obtain ⟨cap,bound⟩ := necessary hg hj p
    refine ⟨cap,?_⟩
    unfold pack_debt
    split
    · rename_i e
      apply le_of_not_gt
      intro bad
      rcases e with e|⟨e,z⟩
      · subst j
        rw [show debt 3=3 by rfl] at bad bound
        exact exclude_three (by omega : k+9*q+3=12*g) p
      · subst j
        subst q
        rw [show debt 5=5 by rfl] at bad bound
        exact exclude_five (by omega : k+5=12*g) p
    · exact bound
  · rintro ⟨cap,bound⟩
    by_cases eq : j=5
    · subst j
      by_cases z : q=0
      · exact (slicing hj cap (by simpa [pack_debt,cut_debt,z] using bound)).sound
      simp only [pack_debt,show (5:ℕ)≠3 by decide,z,show debt 5=5 by rfl,
        false_and,and_false,or_false,if_false,add_zero] at bound
      rcases lt_or_eq_of_le bound with lt|eq
      · exact (slicing hj cap (by rw [show cut_debt 5=6 by rfl]; omega)).sound
      · exact exceptional (by omega) (by omega) eq
    · exact (slicing hj cap (by simpa [pack_debt,cut_debt,eq] using bound)).sound

theorem missed (hg : 0<g) (hj : j<10) :
    (Sampled g k (10*q+j) ∧ ¬RealSplit (15*g) 13 3 5 k (10*q+j)) ↔
      q<g ∧ k+9*q+debt j=12*g ∧ (j=3 ∨ (j=5 ∧ q=0)) := by
  rw [sampled hg hj,packing hg hj,pack_debt]
  split <;> omega

theorem forced (hg : 0<g) (hj : j<10) :
    (RealSplit (15*g) 13 3 5 k (10*q+j) ∧ ¬Guillotine (15*g) 13 3 5 k (10*q+j)) ↔
      0<q ∧ q<g ∧ j=5 ∧ k+9*q+5=12*g := by
  rw [packing hg hj,guillotine hg hj]
  by_cases eq : j=5
  · subst j
    rw [show cut_debt 5=6 by rfl,pack_debt,show debt 5=5 by rfl]
    split <;> omega
  · simp [pack_debt,cut_debt,eq]

theorem every_forced_has_eight (hg : 0<g)
    (p : RealSplit (15*g) 13 3 5 k l) (no : ¬Guillotine (15*g) 13 3 5 k l) :
    ∃ B : Fin 8 → Block, Layout (15*g) 13 3 5 k l B := by
  obtain ⟨q,j,hj,eq⟩ : ∃ q j : ℕ, j<10 ∧ l=10*q+j :=
    ⟨l/10,l%10,by omega,(Nat.div_add_mod l 10).symm⟩
  subst l
  obtain ⟨pos,lt,e,cost⟩ := (forced hg hj).mp ⟨p,no⟩
  subst j
  exact eight pos lt cost

#print axioms guillotine
#print axioms packing
#print axioms missed
#print axioms forced
#print axioms every_forced_has_eight
end PalletLoading.Support.Sampling.Profile.Fifteen
