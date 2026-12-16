import GridWindows
import OrderTactic

/-! Negative certificates for the three extra windows with short
left ends. A window starts at an even aligned column. -/
namespace ThreeRows.Corners
open Block

structure Head where
  east : List Nat
  south : List Nat

def D : Head := ⟨[4,5,5,0],[1,0,0,0,3]⟩
def I : Head := ⟨[1,0],[2,0,3]⟩
def J : Head := ⟨[4,0],[1,0,3]⟩

/-- The suffix is empty or the first interior guard and one
further column, the first column of the next G. -/
structure PanelAt where
  head : Head
  base : Nat
  tail : List Block := []

namespace PanelAt

def south (x : PanelAt) := x.head.south ++ x.tail.flatMap Block.south
def width (x : PanelAt) := x.south.length
def limit (x : PanelAt) := x.base + 3 * x.width
def cell (x : PanelAt) (r j : Nat) := x.base + r * x.width + j

def edges (x : PanelAt) : List Arrow :=
  let h := List.intercalate [7] (x.head.east :: x.tail.map Block.east)
  let east := h.zipIdx.flatMap fun (digit,j) =>
    [0,1,2].map fun r =>
      direct (x.cell r j) (x.cell r (j+1)) (j%2) (digit.testBit r)
  let across := x.south.zipIdx.flatMap fun (digit,j) =>
    [0,1].map fun r =>
      direct (x.cell r j) (x.cell (r+1) j) (2+r) (digit.testBit r)
  east ++ across

def joins (x y : PanelAt) : List Arrow :=
  [0,1,2].map fun r => direct (x.cell r 0) (y.cell r 0) 1 (r != 1)

def sites (x : PanelAt) (col : Bool) : List Pair :=
  let d := x.head.south.length
  if col then [0,1,2].map fun r => (r,d+7)
  else guardWord.map fun i => (2-i/7,d+i%7)

def guards (x : PanelAt) :=
  chain ((x.sites false).map fun (r,j) => x.cell r j)

/-- The head widths in a call agree. Read a group in reversed
order in odd aligned checkerboard positions. -/
def grouped (x : PanelAt) (xs : List PanelAt) (col : Bool) :=
  chain ((x.sites col).flatMap fun (r,j) =>
    let ps := if (r+j)%2 = 0 then xs else xs.reverse
    ps.map fun y => y.cell r j)

end PanelAt

def window (h : Head) (b : Nat) : PanelAt := ⟨h,b,[g,A]⟩

def joinTest : Test :=
  let x := window D 0
  let y := window D x.limit
  ⟨y.limit, (x.edges ++ y.edges ++ x.joins y).toArray,
    (x.guards ++ y.guards).toArray, #[x.grouped [x,y] false]⟩

def compareTest : Test :=
  let x := window I 0
  let y := window J x.limit
  ⟨y.limit, (x.edges ++ y.edges).toArray, (x.guards ++ y.guards ++
    x.grouped [y,x] false ++ x.grouped [y,x] true).toArray, #[]⟩

def crossTest : Test :=
  let x := window D 0
  let y := window D x.limit
  let u := window D y.limit
  let v := window D u.limit
  ⟨v.limit, (x.edges ++ y.edges ++ u.edges ++ v.edges ++
    x.joins u ++ y.joins v).toArray, (x.grouped [x,y,u,v] false).toArray, #[]⟩

set_option maxHeartbeats 90000000
set_option maxRecDepth 100000

theorem join_impossible : Impossible joinTest := by
  intro r h
  order_certificate h using ".proofs/cornerJoin.ord"

theorem compare_impossible : Impossible compareTest := by
  intro r h
  order_certificate h using ".proofs/cornerTest.ord"

theorem cross_impossible : Impossible crossTest := by
  intro r h
  order_certificate h using ".proofs/cornerCross.ord"

end ThreeRows.Corners
