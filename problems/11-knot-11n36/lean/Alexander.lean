import Std

namespace Alexander

structure Crossing where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

/-- Spherogram PD of the 14-crossing target of the specified band. -/
def pd : List Crossing :=
  [⟨6,10,7,9⟩, ⟨8,4,9,3⟩, ⟨2,8,3,7⟩, ⟨5,14,6,15⟩,
   ⟨15,4,16,5⟩, ⟨1,18,2,19⟩, ⟨25,12,26,13⟩, ⟨13,22,14,23⟩,
   ⟨23,16,24,17⟩, ⟨17,24,18,25⟩, ⟨21,27,22,26⟩, ⟨27,21,0,20⟩,
   ⟨10,20,11,19⟩, ⟨11,0,12,1⟩]

def arc (label : Nat) : Nat :=
  (pd.filter fun row => row.c ≤ label).length % pd.length

/-- Coefficients in degrees zero and one of a Wirtinger relation. -/
def entry (crossing : Crossing) (col : Nat) : Int × Int :=
  let reverse := (crossing.b + 1) % 28 == crossing.d
  let i := arc (if reverse then crossing.c else crossing.a)
  let j := arc (if reverse then crossing.a else crossing.c)
  let k := arc crossing.b
  let indicator := fun z => if col = z then (1 : Int) else 0
  (indicator k - indicator j, indicator i - indicator k)

def minor := ((pd.take 13).map fun row => ((List.range 13).map (entry row)).toArray).toArray

def add (a b : List Int) : List Int := List.zipWith (· + ·) a b

/-- Coefficient list of (a+b t) times a polynomial, in ascending degree. -/
def mulLinear (a b : Int) (p : List Int) :=
  add ((p.map (a * ·)) ++ [0]) (0 :: p.map (b * ·))

/-- Laplace expansion along the last remaining row. Each recursive call
deletes one column. Keep all coefficients, including leading zeros. -/
def laplace (matrix : Array (Array (Int × Int))) : Nat → List Nat → List Int
  | 0, _ => [1]
  | n+1, cols =>
    cols.zipIdx.foldl (fun sum (col, j) =>
      let (a,b) := matrix[n]![col]!
      if a == 0 && b == 0 then sum else
        let sign : Int := if (n+j)%2 = 0 then 1 else -1
        add sum (mulLinear (sign*a) (sign*b) (laplace matrix n (cols.eraseIdx j))))
      (List.replicate (n+2) 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem determinantCoefficients :
    laplace minor 13 (List.range 13) = [0,0,0,0,0,0,0,1,0,0,0,0,0,0] := by decide

end Alexander
