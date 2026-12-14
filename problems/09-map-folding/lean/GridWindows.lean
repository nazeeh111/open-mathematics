import OrderProof

/-! The bounded order problems in the proof of three-row map hardness. -/

namespace ThreeRows

inductive Block
  | G | g | X | Y | Z | A | a
  deriving DecidableEq, Inhabited, Repr

open Block

def Block.east : Block → List Nat
  | G => [7,4,6,3,1,7]
  | g => [7,1,3,6,4,7]
  | X => [6,5,5,3,5,4,2,3,3,6,0,0,7]
  | Y => [6,3,5,4,2,5,5,3,3,6,0,0,7]
  | Z => [6,5,5,3,5,4,2,5,5,3,3,6,0,0,7]
  | A | a => []

def Block.south : Block → List Nat
  | G => [3,0,1,3,2,0,3]
  | g => [0,3,1,0,2,3,0]
  | X => [0,2,2,2,3,3,2,2,3,2,0,3,0,3]
  | Y => [0,2,3,3,2,2,2,2,3,2,0,3,0,3]
  | Z => [0,2,2,2,3,3,2,2,2,2,3,2,0,3,0,3]
  | A => [3]
  | a => [0]

def guardWord : List Nat :=
  [0,7,14,15,16,19,12,3,2,9,10,11,18,17,8,1,4,5,6,13,20]

def jointWord : List Nat :=
  [70,28,14,56,57,60,63,17,20,21,16,62,61,15,
   29,75,82,40,26,68,54,12,1,47,48,2,7,6,
   3,49,46,43,44,45,50,4,5,8,11,53,67,25,
   39,81,76,30,22,19,18,64,65,23,37,79,78,32,
   33,36,35,34,31,77,80,38,24,66,52,10,9,51,
   59,58,42,0,13,55,69,27,41,83,72,73,74,71]

def direct (u v p : Nat) (fwd : Bool) : Arrow :=
  if fwd then ⟨u,v,p⟩ else ⟨v,u,p⟩

def chain (w : List Nat) := w.zip w.tail

structure Panel where
  word : List Block
  base : Nat

namespace Panel

def width (u : Panel) := (u.word.flatMap Block.south).length
def limit (u : Panel) := u.base + 3 * u.width
def cell (u : Panel) (r j : Nat) := u.base + r * u.width + j

def edges (u : Panel) : List Arrow :=
  let h := List.intercalate [7] (u.word.map Block.east)
  let v := u.word.flatMap Block.south
  let horizontal := h.zipIdx.flatMap fun (digit,j) =>
    [0,1,2].map fun r =>
      direct (u.cell r j) (u.cell r (j+1)) (j%2) (digit.testBit r)
  let vertical := v.zipIdx.flatMap fun (digit,j) =>
    [0,1].map fun r =>
      direct (u.cell r j) (u.cell (r+1) j) (2+r) (digit.testBit r)
  horizontal ++ vertical

def sites (u : Panel) (i : Nat) : List Pair :=
  let d := ((u.word.take i).flatMap Block.south).length
  let b := u.word[i]!
  let code := if b == G || b == g then guardWord else [0,7,14]
  code.map fun x => (if b == g || b == a then 2 - x/7 else x/7, d + x%7)

def alone (u : Panel) (i : Nat) :=
  (u.sites i).map fun (r,j) => u.cell r j

def guards (u : Panel) : List Pair :=
  u.word.zipIdx.flatMap fun (b,i) =>
    if b == G || b == g then chain (u.alone i) else []

def paired (u v : Panel) (i phase : Nat) : List Nat :=
  ((u.sites i).zip (v.sites i)).flatMap fun ((r,j),(s,k)) =>
    let x := u.cell r j
    let y := v.cell s k
    if (r+j+phase)%2 == 0 then [x,y] else [y,x]

end Panel

def stampTest (k : Nat) : Test :=
  let signs := if k == 2 then [1,0,0,1,1,0,1] else [1,0,0,1,1,0,0,1,1,0,1]
  let given := if k == 2 then #[(0,3),(0,6),(1,7),(5,7)] else
    #[(0,3),(0,7),(0,10),(1,11),(5,11),(9,11)]
  let edges := signs.zipIdx.map fun (s,i) => direct i (i+1) (i%2) (s == 1)
  ⟨signs.length + 1, edges.toArray, given, #[]⟩

def uniqueTest : Test :=
  let u : Panel := ⟨[G],0⟩
  ⟨u.limit, u.edges.toArray, #[], #[chain (u.alone 0)]⟩

def jointTest (i j : Nat) : Test :=
  let x : Panel := ⟨[G],0⟩
  let y : Panel := ⟨[G],x.limit⟩
  let z : Panel := ⟨[G],y.limit⟩
  ⟨z.limit, (x.edges ++ y.edges ++ z.edges).toArray,
    (chain (x.paired y 0 i) ++ chain (z.paired y 0 j)).toArray,
    #[chain (x.paired z 0 0), chain (x.paired z 0 1)]⟩

def endTest (right : Bool) : Test :=
  let x : Panel := ⟨[G,g],0⟩
  let y : Panel := ⟨[G,g],x.limit⟩
  let c := if right then 13 else 0
  let joins := [0,1,2].map fun r =>
    direct (x.cell r c) (y.cell r c) 1 ((r+c)%2 == 0)
  ⟨y.limit, (x.edges ++ y.edges ++ joins).toArray, (x.guards ++ y.guards).toArray,
    #[chain (x.paired y (if right then 1 else 0) 0)]⟩

def transferTest (u v : List Block) (src dst phase : Nat) : Test :=
  let x : Panel := ⟨u,0⟩
  let y : Panel := ⟨v,x.limit⟩
  ⟨y.limit, (x.edges ++ y.edges).toArray,
    (x.guards ++ y.guards ++ chain (x.paired y src phase)).toArray,
    #[chain (x.paired y dst phase)]⟩

def nextTest := transferTest [G,g,A] [G,g,A] 0 1 0
def prevTest := transferTest [a,G,g] [a,G,g] 2 1 1
def eastTest (u v : Block) := transferTest [G,u,g,A] [G,v,g,A] 0 2 0
def westTest (u v : Block) := transferTest [a,G,u,g] [a,G,v,g] 3 1 1

def comparisonTest : Test :=
  let x : Panel := ⟨[A,X,a],0⟩
  let y : Panel := ⟨[A,Y,a],x.limit⟩
  ⟨y.limit, (x.edges ++ y.edges).toArray,
    (chain (x.paired y 0 1) ++ chain (x.paired y 2 1)).toArray, #[]⟩

end ThreeRows
