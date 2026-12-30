import CentralCheck

/-! The universal 26-grid list. Each row gives the orientation, the
two corner polynomials, the column polynomial and the constant and
linear coefficients of the row count. -/
namespace PalletLoading.Central
open Grids

def design : List Piece := [
  ⟨true,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨45,15,0,0⟩,2,0⟩,
  ⟨false,⟨0,0,0,0⟩,⟨118,38,0,0⟩,⟨14,0,0,0⟩,7,2⟩,
  ⟨false,⟨855,285,0,0⟩,⟨0,0,0,0⟩,⟨113,0,19,0⟩,7,2⟩,
  ⟨false,⟨0,0,0,0⟩,⟨251,76,0,0⟩,⟨29,0,0,0⟩,6,2⟩,
  ⟨false,⟨1681,551,0,0⟩,⟨133,38,0,0⟩,⟨99,0,19,0⟩,6,2⟩,
  ⟨true,⟨826,266,0,0⟩,⟨133,38,0,0⟩,⟨45,15,0,0⟩,2,0⟩,
  ⟨false,⟨0,0,0,0⟩,⟨365,114,0,0⟩,⟨44,0,0,0⟩,6,2⟩,
  ⟨false,⟨2566,836,0,0⟩,⟨247,76,0,0⟩,⟨84,0,19,0⟩,6,2⟩,
  ⟨true,⟨1711,551,0,0⟩,⟨247,76,0,0⟩,⟨45,15,0,0⟩,2,0⟩,
  ⟨false,⟨0,0,0,0⟩,⟨479,152,0,0⟩,⟨59,0,0,0⟩,6,2⟩,
  ⟨false,⟨3451,1121,0,0⟩,⟨361,114,0,0⟩,⟨69,0,19,0⟩,6,2⟩,
  ⟨true,⟨2596,836,0,0⟩,⟨361,114,0,0⟩,⟨45,15,0,0⟩,2,0⟩,
  ⟨false,⟨0,0,0,0⟩,⟨593,190,0,0⟩,⟨74,0,0,0⟩,6,2⟩,
  ⟨false,⟨4336,1406,0,0⟩,⟨475,152,0,0⟩,⟨54,0,19,0⟩,6,2⟩,
  ⟨true,⟨3481,1121,0,0⟩,⟨475,152,0,0⟩,⟨45,15,0,0⟩,2,0⟩,
  ⟨false,⟨0,0,0,0⟩,⟨707,228,0,0⟩,⟨89,0,0,0⟩,3,1⟩,
  ⟨false,⟨5221,1691,0,0⟩,⟨648,209,0,0⟩,⟨39,0,19,0⟩,3,1⟩,
  ⟨true,⟨4366,1406,0,0⟩,⟨648,209,0,0⟩,⟨45,15,0,0⟩,1,0⟩,
  ⟨false,⟨0,0,0,0⟩,⟨764,247,0,0⟩,⟨104,0,0,0⟩,3,1⟩,
  ⟨false,⟨6106,1976,0,0⟩,⟨705,228,0,0⟩,⟨24,0,19,0⟩,3,1⟩,
  ⟨true,⟨5251,1691,0,0⟩,⟨705,228,0,0⟩,⟨45,15,0,0⟩,1,0⟩,
  ⟨false,⟨0,0,0,0⟩,⟨821,266,0,0⟩,⟨119,0,0,0⟩,3,1⟩,
  ⟨false,⟨6991,2261,0,0⟩,⟨762,247,0,0⟩,⟨9,0,19,0⟩,3,1⟩,
  ⟨true,⟨6136,1976,0,0⟩,⟨762,247,0,0⟩,⟨45,15,0,0⟩,1,0⟩,
  ⟨true,⟨4366,1406,0,0⟩,⟨589,190,0,0⟩,⟨166,54,59,19⟩,1,0⟩,
  ⟨true,⟨7021,2261,0,0⟩,⟨819,266,0,0⟩,⟨26,9,59,19⟩,1,0⟩
]

def target : Coeff := ⟨5890,1920,878,285⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checked : check design=true := by decide

theorem grid_count : design.length=26 := rfl

set_option maxRecDepth 4096 in
theorem tile_count : total design=target := by decide

theorem all_positive (x y : ℕ) (p : Piece) (hp : p∈design) :
    0<p.cols.val x y ∧ 0<p.rows x := nonempty_grids checked x y p hp

/-- No unnamed choice of pattern is required. The 26 boxes of design
are inside the two walls, aligned, and mutually separated, with exact
total area stated as a polynomial identity. -/
theorem layout (x y : ℕ) :
    let G := fun i : Fin design.length => (design.get i).rect x y
    (∀ i, Aligned 19 (b x) (G i)) ∧
    (∀ i, Within (width.val x y) (height.val x y) (G i)) ∧
    (∀ i j, i≠j → Apart (G i) (G j)) ∧
    (∑ i,(G i).w*(G i).h)=target.val x y*(19*b x) := by
  refine ⟨fun _ => Piece.aligned _ _ _,?_,apart checked x y,?_⟩
  · intro i
    obtain ⟨r,s⟩ := at_piece checked _ (List.get_mem design i)
    exact Piece.within r s _ _
  · rw [← tile_count]
    exact exact_sum checked x y

theorem family (x y : ℕ) :
    Cert (width.val x y) (height.val x y) 19 (b x) 26 (target.val x y*(19*b x)) := by
  have h := certified checked x y
  rw [grid_count,tile_count] at h
  exact h

/-- A duplicate of the initial grid violates the separation check. -/
theorem damaged : check (design.take 1 ++ design)=false := by decide

#print axioms checked
#print axioms tile_count
#print axioms all_positive
#print axioms layout
#print axioms family
#print axioms damaged
end PalletLoading.Central
