import FourteenTable
import GraphTransform

set_option maxHeartbeats 90000000
set_option maxRecDepth 100000
namespace AJTFourteenBridge
open AJT.TraceShell AJT.GraphTransform AJTFourteenTable

private theorem row0 : (List.range 15).map (fun a => kraw (14-a) a 0) = line0 := by rfl
private theorem row1 : (List.range 15).map (fun a => kraw (14-a) a 1) = line1 := by rfl
private theorem row2 : (List.range 15).map (fun a => kraw (14-a) a 2) = line2 := by rfl
private theorem row3 : (List.range 15).map (fun a => kraw (14-a) a 3) = line3 := by rfl
private theorem row4 : (List.range 15).map (fun a => kraw (14-a) a 4) = line4 := by rfl
private theorem row5 : (List.range 15).map (fun a => kraw (14-a) a 5) = line5 := by rfl
private theorem row6 : (List.range 15).map (fun a => kraw (14-a) a 6) = line6 := by rfl
private theorem row7 : (List.range 15).map (fun a => kraw (14-a) a 7) = line7 := by rfl
private theorem row8 : (List.range 15).map (fun a => kraw (14-a) a 8) = line8 := by rfl
private theorem row9 : (List.range 15).map (fun a => kraw (14-a) a 9) = line9 := by rfl
private theorem row10 : (List.range 15).map (fun a => kraw (14-a) a 10) = line10 := by rfl
private theorem row11 : (List.range 15).map (fun a => kraw (14-a) a 11) = line11 := by rfl
private theorem row12 : (List.range 15).map (fun a => kraw (14-a) a 12) = line12 := by rfl
private theorem row13 : (List.range 15).map (fun a => kraw (14-a) a 13) = line13 := by rfl
private theorem row14 : (List.range 15).map (fun a => kraw (14-a) a 14) = line14 := by rfl

private theorem joinRow {a b : List Int} {c d : List (List Int)} (h : a=b) (j : c=d) :
    a::c = b::d := by rw [h,j]

def grid (f : Nat → Nat → Int) := (List.range 15).map fun i => (List.range 15).map (f i)

private theorem shellTable : grid (fun i a => kraw (14-a) a i) = values := by
  exact (joinRow row0
      (joinRow row1
      (joinRow row2
      (joinRow row3
      (joinRow row4
      (joinRow row5
      (joinRow row6
      (joinRow row7
      (joinRow row8
      (joinRow row9
      (joinRow row10
      (joinRow row11
      (joinRow row12
      (joinRow row13
      (joinRow row14
      (rfl : ([] : List (List Int)) = []))))))))))))))))

theorem coefficient {i a : Nat} (hi : i < 15) (ha : a < 15) :
    kraw (14-a) a i = AJTSplit.krav 14 i a := by
  have eq : grid (fun i a => kraw (14-a) a i) = grid (AJTSplit.krav 14) :=
    shellTable.trans tableCorrect.symm
  have row := congrArg (fun l : List (List Int) => l[i]?) eq
  simp [grid,List.getElem?_range hi] at row
  exact row a ha

theorem transform (cs : List Word) (rect : Rect 14 cs) (size : cs.length = 14)
    {i j : Nat} (hi : i < 15) (hj : j < 15) :
    rangeSum 15 (fun p => rangeSum 15 (fun q =>
      AJTSplit.krav 14 i p * AJTSplit.krav 14 j q * W 14 cs p q)) =
      (5:Int)^14 * V 14 cs i j := by
  have eq := groupedTransform 14 cs rect i j
  rw [size] at eq
  rw [← eq]
  apply rangeEq
  intro p hp
  apply rangeEq
  intro q hq
  rw [coefficient hi hp, coefficient hj hq]

private theorem addSums (b : Nat) (f g : Nat → Int) :
    rangeSum b (fun i => f i+g i) = rangeSum b f + rangeSum b g := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [rangeSum, ih]
    omega

private theorem sumZeros (b : Nat) : rangeSum b (fun _ => 0) = 0 := by
  induction b <;> simp_all [rangeSum]

private theorem swapSums (b c : Nat) (f : Nat → Nat → Int) :
    rangeSum b (fun i => rangeSum c (f i)) =
    rangeSum c (fun j => rangeSum b (fun i => f i j)) := by
  induction b with
  | zero => simp [rangeSum, sumZeros]
  | succ b ih => simp only [rangeSum, ih, addSums]

/-- Twice the averaged equation, avoiding any division in the coefficient ring. -/
theorem symmetricTransform (cs : List Word) (rect : Rect 14 cs) (size : cs.length = 14)
    {i j : Nat} (hi : i < 15) (hj : j < 15) :
    rangeSum 15 (fun p => rangeSum 15 (fun q =>
      AJTSplit.krav 14 i p * AJTSplit.krav 14 j q * (W 14 cs p q + W 14 cs q p))) =
      (5:Int)^14 * (V 14 cs i j + V 14 cs j i) := by
  let w := W 14 cs
  let a := AJTSplit.krav 14 i
  let b := AJTSplit.krav 14 j
  have flipped : rangeSum 15 (fun p => rangeSum 15 (fun q => a p*b q*w q p)) =
      (5:Int)^14 * V 14 cs j i := by
    rw [swapSums]
    rw [← transform cs rect size hj hi]
    apply rangeEq
    intro q hq
    apply rangeEq
    intro p hp
    change a p*b q*w q p = b q*a p*w q p
    rw [Int.mul_comm (a p) (b q)]
  change rangeSum 15 (fun p => rangeSum 15 (fun q => a p*b q*(w p q+w q p))) = _
  simp only [Int.mul_add, addSums]
  rw [flipped]
  have direct := transform cs rect size hi hj
  change rangeSum 15 (fun p => rangeSum 15 (fun q => a p*b q*w p q)) = _ at direct
  rw [direct]

#print axioms symmetricTransform

#print axioms coefficient
#print axioms transform
end AJTFourteenBridge
