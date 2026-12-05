import Std

/-! The ten bit positions have order a,b,c,A,B,C,x,y,z,k. A tetrahedron
is the mask of its four vertex labels. Build the entire disk and its three
replacements, then check all three paths from acz to bcz. -/
namespace OctahedralExitPaths

abbrev Cell := Nat
def bit (i : Nat) : Cell := 2^i
def corners (f : Cell) := (List.range 10).filter (fun j => (f &&& bit j) != 0)
def mask (js : List Nat) : Cell := js.foldl (fun f j => f ||| bit j) 0
def oct (m : Nat) : Cell := mask ((List.range 3).map fun j =>
  if m.testBit j then j+3 else j)
def children (m : Nat) : List Cell :=
  let f := oct m
  let i := [1,2,4,7].idxOf m
  if i < 4 then (corners f).map (fun j => (f - bit j) ||| bit (6+i)) else [f]
def disk := (List.range 7).flatMap (fun i => children (i+1))
def pull := (disk.filter (fun f => !f.testBit 8)).map (fun f => f ||| bit 8)
def seam (i : Nat) := mask (8 :: ([3,4,5].erase (3+i)))
def changed (i : Nat) :=
  let s := seam i
  let outside := pull.filter (fun f => f != (s ||| bit i) && f != (s ||| bit 9))
  outside ++ (corners s).map (fun j => ((s-bit j) ||| bit i) ||| bit 9)
def exactPath (i : Nat) (row : List Cell) : Bool :=
  let entry := mask [0,2,8]
  let finish := mask [1,2,8]
  row.length == 13 && row.eraseDups == row &&
  (changed i).length == 13 && row.all (changed i).contains &&
  row.all (fun f => (corners f).length == 4) &&
  (row.zip (row.drop 1)).all (fun (f,g) => (corners (f &&& g)).length == 3) &&
  (row.filter (fun f => f &&& entry == entry)) == row.take 1 &&
  (row.filter (fun f => f &&& finish == finish)) == row.reverse.take 1

def paths : List (List Cell) := [[389, 401, 404, 284, 792, 785, 561, 801, 808, 298, 330, 332, 326], [389, 404, 401, 305, 816, 802, 554, 778, 792, 284, 332, 330, 326], [389, 404, 401, 305, 816, 788, 540, 780, 808, 298, 330, 332, 326]]

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem three_routes : disk.length = 15 ∧ pull.length = 12 ∧ paths.length = 3 ∧
    ((List.range 3).zip paths).all (fun (i,row) => exactPath i row) = true := by
  decide +kernel

#print axioms three_routes
end OctahedralExitPaths
