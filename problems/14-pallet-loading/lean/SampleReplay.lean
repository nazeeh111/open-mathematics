import SampleSound

/-! Independent replay of the sparse certificates for the two boards.
The rational rows are exactly those returned by the sample certificate
generator. Lean validates the four slopes on each board, reconstructs
all row coefficients from the dimensions, and excludes every integer
point in each branch. -/

namespace PalletLoading.Support.Sampling.Certificates.Replay
open Finset

private theorem reject {B : Branch} {T : Finset Item}
    (sub : T⊆B.items) (size : T.card≤32)
    (bad : ∀ x, B.bounded x → (∀ i ∈ T, B.eval i x≤0) → False) : B.Rejects T := by
  refine ⟨sub,size,?_⟩
  intro x ok
  by_contra none
  push_neg at none
  exact bad x ok none

namespace Square

def rows (i : Fin 3) : Finset Item :=
  if i.val=0 then
    {(true,2,3,5),(true,2,4,7),(true,0,3,5),(true,1,3,5),
     (true,0,4,7),(false,2,5,3),(false,1,7,4),(false,0,5,3)}
  else ∅

def branch (i : Fin 3) : Branch := ⟨109,109,7,12,141,9,9,15,15,i⟩

theorem valid : Valid 109 109 7 12 9 9 15 15 := by
  have x : SlopeOK 109 7 12 9 := ⟨0,by decide⟩
  have y : SlopeOK 109 12 7 15 := ⟨0,by decide⟩
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,x,x,y,y⟩

private theorem first : (branch 0).Rejects (rows 0) := by
  apply reject (by simp [rows,branch,Branch.items,slots,insert_subset_iff,singleton_subset_iff]) (by decide)
  intro x ok all
  let k := x 0
  let l := 141-k
  let c : ℤ := x 1
  let e : ℤ := x 2
  let d : ℤ := x 3
  let f : ℤ := x 4
  have cap : k≤141 := ok.1.1
  have a : (k:ℤ)*5+15*(e-c)*3-(c*3+(e-c)*46)≤0 := all (true,2,3,5) (by decide)
  have b : (k:ℤ)*7+15*(e-c)*4-(c*4+(e-c)*63)≤0 := all (true,2,4,7) (by decide)
  have g : c*3+(l:ℤ)*5-15*46≤0 := all (true,0,3,5) (by decide)
  have h : e*3+(l:ℤ)*5-16*46≤0 := all (true,1,3,5) (by decide)
  have u : c*4+(l:ℤ)*7-15*63≤0 := all (true,0,4,7) (by decide)
  have v : (k:ℤ)*3+9*(f-d)*5-(d*5+(f-d)*46)≤0 := all (false,2,5,3) (by decide)
  have r : f*7+(l:ℤ)*4-10*63≤0 := all (false,1,7,4) (by decide)
  have s : d*5+(l:ℤ)*3-9*46≤0 := all (false,0,5,3) (by decide)
  have t : k+l=141 := Nat.add_sub_of_le cap
  have tight : 5*(k:ℤ)=3*c+15 := by omega
  rcases (show k=66 ∨ k=69 ∨ k=72 ∨ k=75 by omega) with h|h|h|h <;> omega

private theorem middle : (branch 1).Rejects (rows 1) := by
  apply reject (by simp [rows]) (by decide)
  intro x ok _
  have a : 135<x 0 := ok.1.2.2.2.1.1
  have b : x 0≤135 := ok.1.2.2.2.2.1
  omega

private theorem last : (branch 2).Rejects (rows 2) := by
  apply reject (by simp [rows]) (by decide)
  intro x ok _
  have a : 135<x 0 := ok.1.2.2.2.1.1
  have b : x 0≤135 := ok.1.2.1
  omega

theorem sparse : Sparse 109 109 7 12 141 9 9 15 15 rows := by
  refine ⟨?_,?_⟩
  · rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    decide
  · intro i
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact first
    · exact middle
    · exact last

theorem exclude : ¬RealPacks 109 109 7 12 141 := sparse_sound valid sparse
end Square

namespace Rectangle

def rows (i : Fin 3) : Finset Item :=
  if i.val=0 then {(false,2,8,5),(false,0,3,2),(false,1,3,2)}
  else if i.val=1 then
    {(true,2,5,8),(true,1,2,3),(true,0,1,2),(false,2,8,5),(false,1,3,2)}
  else {(true,2,1,1),(true,0,1,2)}

def branch (i : Fin 3) : Branch := ⟨214,116,11,17,132,10,6,9,19,i⟩

theorem valid : Valid 214 116 11 17 10 6 9 19 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    ⟨4,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩⟩

private theorem first : (branch 0).Rejects (rows 0) := by
  apply reject (by simp [rows,branch,Branch.items,slots,insert_subset_iff,singleton_subset_iff]) (by decide)
  intro x ok all
  let k := x 0
  let l := 132-k
  let d : ℤ := x 3
  let f : ℤ := x 4
  have cap : k≤100 := ok.1.2.2.2.1.1
  have a : (k:ℤ)*5+6*(f-d)*8-(d*8+(f-d)*53)≤0 := all (false,2,8,5) (by decide)
  have b : d*3+(l:ℤ)*2-6*38≤0 := all (false,0,3,2) (by decide)
  have c : f*3+(l:ℤ)*2-7*38≤0 := all (false,1,3,2) (by decide)
  have t : k+l=132 := Nat.add_sub_of_le (by omega)
  rcases (show k=98 ∨ k=99 ∨ k=100 by omega) with h|h|h <;> omega

private theorem middle : (branch 1).Rejects (rows 1) := by
  apply reject (by simp [rows,branch,Branch.items,slots,insert_subset_iff,singleton_subset_iff]) (by decide)
  intro x ok all
  let k := x 0
  let l := 132-k
  let c : ℤ := x 1
  let e : ℤ := x 2
  let d : ℤ := x 3
  let f : ℤ := x 4
  have a : 100<k := ok.1.2.2.2.1.1
  have b : k≤108 := ok.1.2.2.2.2.1
  have order : x 3+12≤x 4 := ok.1.2.2.2.2.2
  have g : (l:ℤ)*8+10*(e-c)*5-(c*5+(e-c)*53)≤0 := all (true,2,5,8) (by decide)
  have h : e*2+(k:ℤ)*3-11*38≤0 := all (true,1,2,3) (by decide)
  have u : c*1+(k:ℤ)*2-10*24≤0 := all (true,0,1,2) (by decide)
  have v : (k:ℤ)*5+6*(f-d)*8-(d*8+(f-d)*53)≤0 := all (false,2,8,5) (by decide)
  have r : f*3+(l:ℤ)*2-7*38≤0 := all (false,1,3,2) (by decide)
  have t : k+l=132 := Nat.add_sub_of_le (by omega)
  rcases (show k=101 ∨ k=102 by omega) with h|h <;> omega

private theorem last : (branch 2).Rejects (rows 2) := by
  apply reject (by simp [rows,branch,Branch.items,slots,insert_subset_iff,singleton_subset_iff]) (by decide)
  intro x ok all
  let k := x 0
  let l := 132-k
  let c : ℤ := x 1
  let e : ℤ := x 2
  have cap : k≤132 := ok.1.1
  have a : 108<k := ok.1.2.2.2.2.1
  have h : (l:ℤ)*1+10*(e-c)*1-(c*1+(e-c)*10)≤0 := all (true,2,1,1) (by decide)
  have u : c*1+(k:ℤ)*2-10*24≤0 := all (true,0,1,2) (by decide)
  have t : k+l=132 := Nat.add_sub_of_le cap
  omega

theorem sparse : Sparse 214 116 11 17 132 10 6 9 19 rows := by
  refine ⟨?_,?_⟩
  · rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    decide
  · intro i
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact first
    · exact middle
    · exact last

theorem exclude : ¬RealPacks 214 116 11 17 132 := sparse_sound valid sparse
end Rectangle

/-- A positive guessed slope can be too small even though twice its
width exceeds the wall. The activation check detects this case. -/
theorem bad_slope : ¬SlopeOK 5 3 1 3 ∧ SlopeOK 5 3 1 5 := by
  refine ⟨?_,⟨0,by decide⟩⟩
  rintro ⟨i,_,_,half,_,test⟩
  have h : i=0 := by omega
  rw [h] at test
  exact absurd test (by decide)

#print axioms Square.valid
#print axioms Square.sparse
#print axioms Square.exclude
#print axioms Rectangle.valid
#print axioms Rectangle.sparse
#print axioms Rectangle.exclude
#print axioms bad_slope
end PalletLoading.Support.Sampling.Certificates.Replay
