import Std

namespace StubChoices

-- 0,1,2 count active flanks. 3 means the stub color is unavailable.
abbrev Column := Nat × Nat

def options := (List.range 4).flatMap fun i => (List.range 4).map (i, ·)

-- Simultaneous renaming of the six colors permutes the columns.
def multisets : Nat → List Column → List (List Column)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, c::cs =>
    ((multisets n (c::cs)).map (c :: ·)) ++ multisets (n+1) cs

def live (v : List Nat) := v.filter (· < 3)
def light (v : List Nat) : Bool := (live v).sum ≤ (live v).length
def distinctPair (cols : List Column) (budget : Nat) := cols.zipIdx.any fun (a,i) =>
  cols.zipIdx.any fun (b,j) =>
    i != j && a.1 < 3 && b.2 < 3 && a.1 + b.2 ≤ budget

def exceptional (cols : List Column) :=
  cols.count (0,1) == 1 && cols.count (2,3) == 1 && cols.count (3,3) == 4

def check (cols : List Column) :=
  !(light (cols.map Prod.fst) && light (cols.map Prod.snd) &&
    distinctPair cols 4 && !(distinctPair cols 2)) ||
    exceptional cols || exceptional (cols.map Prod.swap)

set_option maxRecDepth 10000 in
theorem obstruction : (multisets 6 options).all check = true := by native_decide

#print axioms obstruction
end StubChoices
