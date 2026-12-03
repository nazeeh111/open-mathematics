import Lean

namespace RecursivePorts

/-- In a capped branch, each listed color records the length of the alternating
continuation beyond an edge of the cap color. Missing colors have length zero. -/
structure State where
  cap : Nat
  arms : List (Nat × Nat)
  deriving DecidableEq, Repr

abbrev Family := List State

def depth (s : State) (color : Nat) : Nat :=
  ((s.arms.find? (fun arm => arm.1 == color)).map Prod.snd).getD 0

def siblings (s t : State) : Bool :=
  s.cap != t.cap && depth s t.cap + depth t s.cap <= 1

/-- Join the two cap leaves and supply their new parent edge in each legal color. -/
def merge (xs ys : Family) : Family :=
  xs.flatMap fun s => ys.flatMap fun t =>
    if siblings s t then
      (List.range 6).filterMap fun c =>
        if c != s.cap && c != t.cap && depth s c <= 1 && depth t c <= 1 then
          some ⟨c, [(s.cap, 1 + depth s c), (t.cap, 1 + depth t c)]⟩
        else none
    else []

def rename (table : List Nat) (xs : Family) : Family :=
  xs.map fun s => ⟨table.getD s.cap 6,
    s.arms.map fun (c,n) => (table.getD c 6,n)⟩

def A : Family := [⟨0, [(1,1), (2,2)]⟩]
def oldB : State := ⟨0, [(1,2), (2,2)]⟩
def B : Family := [oldB, ⟨3, [(1,1), (2,1)]⟩]

def aLeft  := [1,4,5,3,0,2]
def aRight := [2,0,3,1,4,5]
def bLeft  := [1,0,4,2,3,5]
def bRight := [2,0,5,1,3,4]
def rootLeft  := [0,2,3,4,1,5]
def rootRight := [1,4,5,2,0,3]

/-- All six relabelings biject the palette onto itself. -/
theorem permutations_valid :
    [aLeft,aRight,bLeft,bRight,rootLeft,rootRight].all (fun p =>
      p.length == 6 && (List.range 6).all fun c => p.count c == 1) = true := by decide

def step (xy : Family × Family) : Family × Family :=
  (merge (rename aLeft xy.2) (rename aRight xy.1),
   merge (rename bLeft xy.1) (rename bRight xy.1))

theorem base_step : step (A,[oldB]) = (A,B) := by decide
theorem closed_step : step (A,B) = (A,B) := by decide

/-- At depth zero each frontier cap and its alternating continuations are fixed. -/
def levels : Nat → Family × Family
  | 0 => (A,[oldB])
  | r+1 => step (levels r)

theorem positive_levels (r : Nat) : levels (r+1) = (A,B) := by
  induction r with
  | zero => exact base_step
  | succ r ih =>
    change step (levels (r+1)) = (A,B)
    rw [ih]
    exact closed_step

def rootCaps (ys : Family) : Family := merge (rename rootLeft ys) (rename rootRight ys)

theorem no_root_cap (r : Nat) : rootCaps (levels r).2 = [] := by
  cases r with
  | zero => decide
  | succ r => rw [positive_levels]; decide

/-- Without the new edge, the two original root arms coexist. -/
theorem root_original_compatible :
    (rename rootLeft [oldB]).all (fun s =>
      (rename rootRight [oldB]).all fun t => siblings s t) = true := by decide

end RecursivePorts
