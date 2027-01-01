import SpareBins

/-! Examples for the two-filling verifier. Values on the two faces refer
to the 12 by 11 opposed-opening example with 2 by 3 tiles. -/
namespace PalletLoading.Spare

private def side : Gap := ⟨0,2,0,0,6,0⟩
private def transfer : Gap := ⟨4,1,0,2,0,0⟩

/-- With a gap of six vacancies on the first face, one B is below
the continuing A. After the gap is filled there are three Bs below it. -/
example : ∃ d : ℤ, (3:ℤ)*d = (2:ℤ)*((0:ℤ)-0)+6-0 ∧
     ∀ k : ℕ, k ≤ 1+1 → (k ≤ 1 ↔ (k:ℤ)+d ≤ (3:ℤ)) := by
  apply (ordinate_iff (a := 2) (b := 3) (i := 0) (j := 0) (h := 6)
    (h' := 0) (s := 1) (t := 3) (m := 1) (by decide)).mp
  decide

example : Gap.balanced 3 2 side ∧ changed [side] = 1 := by
  exact ⟨rfl,by decide⟩

example : total transfers [transfer] ≤ 1 := by
  apply single_transfer (a := 2) (b := 3) (by decide) (by decide)
  · intro g hg
    simp at hg
    subst g
    exact ⟨rfl,rfl⟩
  · decide
  · decide

example : ∀ i j : ℕ, 2*i+3*j = 11 →
    (i=4 ∧ j=1) ∨ (i=1 ∧ j=3) := by
  intro i j h
  exact two_fillings (a := 2) (b := 3) (u := 1) (v := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) h

#print axioms two_fillings
#print axioms threshold_iff
#print axioms ordinate_iff
#print axioms charged_bins
#print axioms gap_direction
#print axioms single_transfer
#print axioms packet_unique
#print axioms total_fields

end PalletLoading.Spare
