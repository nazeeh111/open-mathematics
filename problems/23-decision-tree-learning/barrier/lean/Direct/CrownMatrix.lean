import Direct.CrownColors
import Direct.CrownRow
import Direct.CrownMask

/-! The two-flip matrix of an increasing restriction and its common witness. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {S M : Finset I} {f : Fb I}
  {x y : Input I}

def changes (x y : Input I) (b : Bool) := univ.filter (fun i => arrives x y i b)

/-- We need just the lower corner to decide whether a double flip
has made an increasing section constantly one. -/
def matrix (f : Fb I) (S : Finset I) (x y : Input I) (i : I) :=
  (changes x y false).filter (fun j =>
    slice f S (pin (pin x i true) j false) (fun _ => false) = true)

omit [DecidableEq I] in
theorem change_mem {b : Bool} {i : I} :
    i ∈ changes x y b ↔ arrives x y i b := by simp [changes]

theorem force_matrix (h : increasing f) (a : live (slice f S x))
    (e : live (slice f S y)) (diff : slice f S x ≠ slice f S y)
    (away : ∀ i ∈ S, x i = y i)
    (stuck : ∀ i, x i ≠ y i → ¬ live (slice f S (pin x i (y i)))) :
    ∃ k ∈ changes x y true ∪ changes x y false, needed f S k := by
  have counts (U : Finset I) (sub : S ⊆ U) (ok : moduleOn f U) (b : Bool) :
      (changes x y b ∩ U).Nonempty := by
    obtain ⟨j,hj,r⟩ := both_colors h sub ok a e diff stuck b
    exact ⟨j,mem_inter.mpr ⟨change_mem.mpr r,hj⟩⟩
  have plain : moduleOn f univ := by
    intro c d _ _
    funext v
    apply congrArg f
    ext k
    simp [splice]
  have first := (counts univ (subset_univ _) plain true).mono inter_subset_left
  obtain ⟨k,hk,pick⟩ := common_pick (J := changes x y false) (r := matrix f S x y)
    first (fun _ _ => filter_subset _ _)
  refine ⟨k,hk,?_,?_⟩
  · intro ks
    rcases mem_union.mp hk with l|r
    · exact (change_mem.mp l).1 (away k ks)
    exact (change_mem.mp r).1 (away k ks)
  intro M sub ok
  have single (i : I) (b : Bool) (hi : i ∈ changes x y b) :
      constOn f S (pin x i b) b := by
    obtain ⟨d,p⟩ := change_mem.mp hi
    have t := moved_color h a (stuck i d)
    rwa [p] at t
  apply pick M (counts M sub ok true) (counts M sub ok false)
  · intro i hi im j hj
    obtain ⟨jm,bright⟩ := mem_filter.mp hj
    refine mem_inter.mpr ⟨jm,?_⟩
    apply Classical.byContradiction
    intro out
    have dark := second_move (c := true) sub ok a (single j false jm) out im (fun _ => false)
    rw [pin_commute x false true (show j ≠ i from by rintro rfl; exact out im)] at dark
    exact Bool.false_ne_true (dark.symm.trans bright)
  intro i hi out j hj
  have p := mem_inter.mp hj
  exact mem_filter.mpr ⟨p.1,second_move sub ok a (single i true hi) out p.2 _⟩

end Direct.Crown
