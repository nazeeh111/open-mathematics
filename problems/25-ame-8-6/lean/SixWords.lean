import Std

/-! Finite graph-label certificate for the pure 27-word code on six quhexes.
Packed integers use least significant digit first. The analytic Weyl action on
the normalized graph-state vectors is supplied in six-words.md. -/
namespace AME86.SixWords

def sites := List.range 6
def pairs : List (Nat × Nat) :=
  sites.flatMap fun i => (sites.filter (i < ·)).map fun j => (i,j)
def bitGraph : List Nat := [12,20,3,49,42,24]
def tritGraph : List Nat := [246,10,30,90,270,82]
def digit (p x i : Nat) := x / p^i % p
def dot (p x y : Nat) := ((sites.map fun i => digit p x i * digit p y i).sum) % p

def seeds : List (Nat × Nat) :=
  [(45,704),(13,99),(43,612),(3,649),(22,469),(62,81),(29,335),(48,28),(34,450)]

def words : List (Nat × Nat) := seeds.flatMap fun (b,z) => (List.range 3).map fun k =>
  (b,(sites.map fun i => (digit 3 z i + k * digit 3 366 i) % 3 * 3^i).sum)

/-- For each pair, two binary and two ternary covectors annihilating its errors. -/
def witnesses : List (Nat × Nat × Nat × Nat) :=
  [(28,32,27,81),(16,32,81,276),(2,48,99,249),(14,34,9,303),(2,28,9,27),
   (8,32,81,243),(21,33,100,243),(1,40,11,297),(1,28,27,92),(19,35,1,243),
   (11,35,1,300),(3,24,33,83),(4,35,1,3),(2,4,3,101),(1,4,3,9)]

def annihilates (p : Nat) (g : List Nat) (i j w : Nat) : Bool :=
  digit p w i == 0 && digit p w j == 0 && dot p w g[i]! == 0 && dot p w g[j]! == 0

/-- With e_i,e_j among the generators, a nonzero minor on two other rows
certifies independence of all four displacement generators. -/
def rankFour (p : Nat) (g : List Nat) (i j : Nat) : Bool :=
  pairs.any fun (r,s) => r != i && r != j && s != i && s != j &&
    (digit p g[i]! r * digit p g[j]! s) % p != (digit p g[i]! s * digit p g[j]! r) % p

def check (ij : Nat × Nat) (w : Nat × Nat × Nat × Nat) : Bool := Id.run do
  let (i,j) := ij
  let (a,b,c,d) := w
  let signatures := words.map fun (x,y) =>
    ((dot 2 a x * 2 + dot 2 b x) * 3 + dot 3 c y) * 3 + dot 3 d y
  return rankFour 2 bitGraph i j && rankFour 3 tritGraph i j &&
    annihilates 2 bitGraph i j a && annihilates 2 bitGraph i j b &&
    annihilates 3 tritGraph i j c && annihilates 3 tritGraph i j d &&
    decide signatures.Nodup

theorem sourceGraphs :
    (pairs.zipIdx.map (fun ((i,j),k) => digit 2 bitGraph[i]! j * 2^k)).sum = 28838 ∧
    (sites.all fun i => sites.all fun j =>
      (digit 2 bitGraph[i]! j == digit 2 bitGraph[j]! i) &&
      (digit 3 tritGraph[i]! j == if (i+1)%6 == j || (j+1)%6 == i then 1 else 0)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem everyPairCertified :
    words.length = 27 ∧ pairs.length = 15 ∧ witnesses.length = pairs.length ∧
      (pairs.zip witnesses).all (fun (ij,w) => check ij w) = true := by
  decide +kernel

end AME86.SixWords

#print axioms AME86.SixWords.everyPairCertified
