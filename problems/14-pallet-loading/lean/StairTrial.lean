import StairCheck

/-! Kernel checks for ordinary, malformed, and very long records.
All coordinates and counts below are in the original dimensions.
None of the tests enumerate the repeated grids. -/

namespace PalletLoading.Support.Sampling.Profile.Runs

/-- The grids at the left grow by one column at each step. The
opposite grids shrink by one. Together they tile a full strip. -/
def pair (N : ℕ) (i : Fin 2) : Run :=
  if i.val=0 then ⟨true,N,1,⟨0,0⟩,0,⟨1,1⟩⟩
  else ⟨true,N,1,⟨3,3⟩,0,⟨N,-1⟩⟩

private def invalid (N : ℕ) (i : Fin 2) : Run :=
  if i.val=0 then pair N i else ⟨true,N,1,⟨3,2⟩,0,⟨N,-1⟩⟩

private def outer (i : Fin 2) : Run :=
  if i.val=0 then ⟨true,3,1,⟨0,4⟩,0,⟨1,0⟩⟩
  else ⟨false,1,1,⟨3,0⟩,6,⟨1,0⟩⟩

/-- The second run collides only at an interior index of the first. -/
theorem interior : check 11 15 3 5 1 3 outer=false ∧
    collide 3 5 (outer 0) (outer 1)=true := by decide

/-- Both ends are in bounds, but the two runs overlap after the
first grid. -/
theorem malformed :
    (invalid 10 1).check 33 50 3 5=true ∧ check 33 50 3 5 0 110 (invalid 10)=false ∧
    check 33 50 3 5 0 109 (pair 10)=false ∧ check 32 50 3 5 0 110 (pair 10)=false := by
  decide

theorem huge :
    let n := 2^220
    check (3*(n+1)) (5*n) 3 5 0 (n*(n+1)) (pair n)=true := by decide

theorem huge_packing :
    let n := 2^220
    RealPacks (3*(n+1)) (5*n) 3 5 (n*(n+1)) := by
  simpa only [zero_add] using count_sound huge

#print axioms interior
#print axioms malformed
#print axioms huge
#print axioms huge_packing
end PalletLoading.Support.Sampling.Profile.Runs
