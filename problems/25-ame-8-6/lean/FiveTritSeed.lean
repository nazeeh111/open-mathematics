import Std

/-! The X and Z halves each occupy eight little-endian ternary coordinates.
A pair of disjoint bit masks encodes the positions of digits one and two. -/
namespace AME86.FiveTritSeed

abbrev Word := Nat × Nat
def generators : List Word := [(31,0), (3840,4096), (9398,36929), (49172,1899), (430,50176), (1955,24656)]

def plus (u v : Word) : Word :=
  let uz := 65535 - (u.1 ||| u.2)
  let vz := 65535 - (v.1 ||| v.2)
  ((u.1 &&& vz) ||| (v.1 &&& uz) ||| (u.2 &&& v.2),
   (u.2 &&& vz) ||| (v.2 &&& uz) ||| (u.1 &&& v.1))

def words : List Word := generators.foldl (fun w g =>
  w ++ w.map (plus g) ++ w.map (plus (g.2,g.1))) [(0,0)]
def support (w : Word) : Nat :=
  let u := w.1 ||| w.2
  (u % 256) ||| (u / 256)
def supports := words.map support
def weight (s : Nat) := ((List.range 8).filter (fun i => s.testBit i)).length
def fiveSets := (List.range 256).filter (fun s => weight s == 5)
def population (s : Nat) :=
  (supports.filter fun m => m &&& s == m).length

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stabilizerSupports :
    supports.length = 729 ∧
    ((List.range 9).map fun j => (supports.filter fun m => weight m == j).length)
      = [1,0,0,0,0,30,134,282,282] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fiveSiteRanks :
    (fiveSets.filter fun s => population s == 9) = [31,182] ∧
    (fiveSets.filter fun s => population s == 3).length = 7 ∧
    (fiveSets.filter fun s => population s == 1).length = 47 ∧
    fiveSets.length = 56 := by decide +kernel

#print axioms stabilizerSupports
#print axioms fiveSiteRanks
end AME86.FiveTritSeed
