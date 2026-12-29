import PaperScale
import ThreeSquares

/-! A compact check of Noel Friedrich's 1038-sheet placement.
The coordinates come from the file forp_1038s-1189x841-37x26.txt in
the paper-packing repository, revision 409da61bcb9ca1e5a601e90e242a7bf637c44995.
The stored placement uses the axes in reverse order. After transposition,
joining adjacent rows gives the thirteen grids checked below. -/

namespace PalletLoading.Paper
open Lines Grids Samples

/-- Lower left corner (x,y), followed by column and row counts. -/
def wide (x y c r : ℕ) : Box := ⟨x,y,37*c,26*r⟩
def tall (x y c r : ℕ) : Box := ⟨x,y,26*c,37*r⟩

def grids : List Box :=
  [wide 0 0 30 4,
   tall 1110 0 3 3,
   wide 0 104 27 7,
   tall 999 104 3 5,
   wide 1077 111 3 28,
   tall 0 286 38 5,
   wide 988 289 1 7,
   tall 1025 289 2 5,
   tall 0 471 39 5,
   wide 1014 474 1 7,
   tall 1051 474 1 5,
   tall 0 656 40 5,
   wide 1040 659 1 7]

private theorem fits : ∀ p ∈ grids, Within 1189 841 p := by
  simp [grids,wide,tall,Within]

private theorem aligned : ∀ p ∈ grids, Aligned 37 26 p := by
  simp [grids,wide,tall,Aligned]

set_option maxHeartbeats 1200000 in
private theorem separate : grids.Pairwise Apart := by
  simp [grids,wide,tall,List.pairwise_cons,Apart]

/-- Containment, disjoint interiors, grid dimensions and the full count
are checked in Lean, without importing an external placement file. -/
theorem thirteen : Cert 1189 841 37 26 13 (1038*(37*26)) := by
  have size : (grids.map Weight).sum=1038*(37*26) := by decide
  rw [← size]
  exact list_cert _ aligned fits separate

theorem yes_1038 : RealPacks 1189 841 37 26 1038 :=
  thirteen.sound (by decide) (by decide)

theorem exact_count (n : ℕ) : RealPacks 1189 841 37 26 n ↔ n≤1038 :=
  ⟨upper,restrict yes_1038⟩

theorem reduced_count (n : ℕ) : RealPacks 868 614 27 19 n ↔ n≤1038 :=
  (same_count n).symm.trans (exact_count n)

/-- Every instance in the same labeled profile class has this threshold. -/
theorem all_equivalent {A B u v : ℕ} (same : SameProfiles 1189 841 37 26 A B u v)
    (n : ℕ) : RealPacks A B u v n ↔ n≤1038 := by
  have := least same
  have e := AxisChange.equivalent (n:=n) (by decide : 0<37) (by decide : 0<26)
    (by omega : 0<u) (by omega : 0<v) same.1 same.2
  exact e.symm.trans (exact_count n)

#print axioms thirteen
#print axioms yes_1038
#print axioms exact_count
#print axioms reduced_count
#print axioms all_equivalent
end PalletLoading.Paper
