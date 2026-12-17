import BranchTable

/-!
Boundary calculation for a unicyclic graph. A message gives the bit
required at the upper end of a branch in either possible layer. The
two choices may have different realizations inside the branch.
-/
namespace Branches

abbrev Q := Fin 4

def low (x : Q) : Bool := x.val.testBit 0
def high (x : Q) : Bool := x.val.testBit 1
def mk (x y : Bool) : Q := ⟨x.toNat + 2*y.toNat, by cases x <;> cases y <;> decide⟩
def read (m : Q) (i : Bool) : Bool := if i then high m else low m
def parity (x : Q) : Bool := low x ^^ high x
def flip (x : Q) (w : Bool) := mk (low x ^^ w) (high x ^^ w)

def minority (a b c : Q) : Q :=
  if a = b then c else if b = c then a else if c = a then b else
  mk (!(low a ^^ low b ^^ low c)) (!(high a ^^ high b ^^ high c))

def merge (a b c : Q) (w : Bool) := flip (minority a b c) w

private theorem stepParity : ∀ (a b c : Q) (w : Bool),
    parity (merge a b c w) = (parity a ^^ parity b ^^ parity c) := by
  decide +kernel

/-- At a node the bit at the new parent is the bit in its layer
at the node plus the weight of the new edge. -/
private theorem step : ∀ (a b c : Q) (w i : Bool),
    ∃ (j k l : Bool) (p : Q), (i ^^ j ^^ k ^^ l) = false ∧
      read p j = read a j ∧ read p k = read b k ∧ read p l = read c l ∧
      (read p i ^^ w) = read (merge a b c w) i := by
  decide +kernel

inductive Branch
| tip (m : Q)
| grow (w : Bool) (a b c : Branch)

def value : Branch → Q
  | .tip m => m
  | .grow w a b c => merge (value a) (value b) (value c) w

def total : Branch → Bool
  | .tip m => parity m
  | .grow _ a b c => total a ^^ total b ^^ total c

def Fits : Branch → Bool → Bool → Prop
  | .tip m, i, x => read m i = x
  | .grow w a b c, i, x =>
    ∃ (j k l : Bool) (p : Q), (i ^^ j ^^ k ^^ l) = false ∧
      Fits a j (read p j) ∧ Fits b k (read p k) ∧ Fits c l (read p l) ∧
      (read p i ^^ w) = x

theorem tree (t : Branch) :
    parity (value t) = total t ∧ ∀ i, Fits t i (read (value t) i) := by
  induction t with
  | tip _ => exact ⟨rfl, fun _ => rfl⟩
  | grow w a b c ha hb hc =>
    constructor
    · rw [value,stepParity,ha.1,hb.1,hc.1,total]
    · intro i
      obtain ⟨j,k,l,p,even,aj,bk,cl,e⟩ := step (value a) (value b) (value c) w i
      refine ⟨j,k,l,p,even,?_,?_,?_,e⟩
      · rw [aj]; exact ha.2 j
      · rw [bk]; exact hb.2 k
      · rw [cl]; exact hc.2 l

/-- State is the layer of the arriving cycle edge and the bit
at its terminal end. Departure includes a unit-weight edge. -/
def Holds (s : Mat) (i j : Q) : Prop := (s.row i).testBit j.val = true

private theorem soundPort : ∀ a b i j : Q,
    ((port a b).row i).testBit j.val = true →
    ∃ (k l : Bool) (p : Q),
      (low i ^^ low j ^^ k ^^ l) = false ∧
      read p (low i) = high i ∧ (read p (low j) ^^ true) = high j ∧
      read p k = read a k ∧ read p l = read b l := by
  decide +kernel

abbrev Pair := Branch × Branch
def Split (t : Pair) := total t.1 ^^ total t.2
def Realized (t : Pair) (i j : Q) : Prop :=
  ∃ (k l : Bool) (p : Q), (low i ^^ low j ^^ k ^^ l) = false ∧
    read p (low i) = high i ∧ (read p (low j) ^^ true) = high j ∧
    Fits t.1 k (read p k) ∧ Fits t.2 l (read p l)

theorem atPort (t : Pair) (i j : Q)
    (h : Holds (port (value t.1) (value t.2)) i j) : Realized t i j := by
  obtain ⟨k,l,p,r,s,v,u,w⟩ := soundPort _ _ _ _ h
  refine ⟨k,l,p,r,s,v,?_,?_⟩
  · rw [u]; exact (tree _).2 k
  · rw [w]; exact (tree _).2 l

end Branches
