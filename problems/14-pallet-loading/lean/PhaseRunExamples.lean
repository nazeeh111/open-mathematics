import PhasePartial

/-! Concrete words for the five by five kernel example.
The four tiles are (x,y,width,height) = (0,0,3,2), (3,0,2,3),
(2,3,3,2), (0,2,2,3). The only missing cell is (2,2). -/
namespace PalletLoading.Phase.Examples
open PalletLoading.Phase

def left := constant 1 1 0 0
def middle : Words := ⟨[0,2], []⟩
def right := constant 1 1 2 1

theorem firstCut : Cut 2 3 1 left left 0 0 := by
  exact Cut.stayA (w:=⟨[],[0]⟩) (z:=⟨[],[0]⟩) 0
    (Cut.stayB (w:=⟨[],[]⟩) (z:=⟨[],[]⟩) 0 .done)

theorem secondCut : Cut 2 3 2 left middle 0 1 := by
  exact Cut.stayA (w:=⟨[],[0]⟩) (z:=⟨[2],[]⟩) 0
    (Cut.gap (w:=⟨[],[]⟩) (z:=⟨[],[]⟩) 0 1 1 0 0 1 rfl .done)

theorem thirdCut : Cut 2 3 3 middle right 1 0 := by
  exact Cut.gap (w:=⟨[2],[]⟩) (z:=⟨[2],[]⟩) (l:=0) (r:=0) 1 0 0 1 1 0 rfl
    (Cut.stayA (w:=⟨[],[]⟩) (z:=⟨[],[]⟩) 2 .done)

theorem lastCut : Cut 2 3 4 right right 0 0 := by
  exact Cut.stayB (w:=⟨[2],[]⟩) (z:=⟨[2],[]⟩) 1
    (Cut.stayA (w:=⟨[],[]⟩) (z:=⟨[],[]⟩) 2 .done)

theorem before : Sweep 2 3 left 0 middle 1 1 :=
  (Sweep.first.next firstCut).next secondCut

theorem after : Sweep 2 3 middle 1 right 0 1 :=
  (Sweep.first.next thirdCut).next lastCut

example : middle.runCount + 4*(0+1) ≤ 2*(5/(2*3)) + 8*1 + 2 :=
  prefix_bound (m:=1) (n:=1) (f:=0) (g:=0) (by decide) (by decide)
    (by decide) before rfl

theorem wallCheck : middle.runCount + 2*(0+0) ≤ 2*(5/(2*3)) + 4*1 + 2 :=
  interior_bound (m:=1) (n:=1) (f:=0) (g:=0) (u:=1) (v:=1) (h:=2) (j:=1)
    (by decide) (by decide) (by decide) before after rfl rfl

-- At column two, put a hole at height two and retain the old tile
-- crossing the current stopping height. The hybrid list still equals left.
example : left.runCount ≤ 2*(5/(2*3)) + 8*1 + 8 := by
  have path : Sweep 2 3 left 0 left 0 0 := Sweep.first.next firstCut
  have same : Cut 2 3 2 left left 0 0 :=
    Cut.stayA (w:=⟨[],[0]⟩) (z:=⟨[],[0]⟩) 0
      (Cut.stayB (w:=⟨[],[]⟩) (z:=⟨[],[]⟩) 0 .done)
  have part : Partial 2 3 2 left left :=
    ⟨⟨[0],[],0,0,rfl,rfl⟩,⟨[],[0],0,0,rfl,rfl⟩⟩
  exact partial_bound (H:=5) (K:=1) (m:=1) (n:=1) (f:=0) (g:=0)
    (by decide) (by decide) (by decide) path same (by decide) (by decide) part (by decide)

-- The raw run count can attain the odd upper bound. Two insertions of
-- length three split the same symbol repeatedly without spending price.
def splitWord := [0,1,1,1,0,2,2,2,0]

#guard runs splitWord == 5
#guard runs ([] : List ℕ) == 0
#guard price 3 0 3 == 0
#guard price 3 4 1 == 0
#guard price 3 4 2 == 1
#eval (left.runCount,middle.runCount,right.runCount)
#eval (runs splitWord, price 3 4 1,price 3 4 2)
#print axioms wallCheck
end PalletLoading.Phase.Examples
