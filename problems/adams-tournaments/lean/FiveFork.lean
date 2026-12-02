import Std
namespace Adam.FiveFork

abbrev Run := Nat × Nat

def types : List Run :=
  ((List.range 3).flatMap fun a => (List.range 8).map fun o => (2^a, 56+o)) ++
  ((List.range 3).flatMap fun b => (List.range 8).map fun i => (8*i+7, 2^(3+b))) ++
  ((List.range 3).flatMap fun a => (List.range 3).map fun b => (2^a, 2^(3+b)))

def flips : List (Nat × Nat) := [(5,0),(5,1),(5,2),(3,0),(4,1)]

def arc (side : Bool) (flip : Option (Nat × Nat)) (runs : List Run) (i j : Nat) : Bool :=
  if i < 6 && j < 6 then
    if flip == some (i,j) then false
    else if flip == some (j,i) then true
    else
      let rows : Array Nat := #[18,12,25,if side then 49 else 33,if side then 34 else 42,7]
      rows[i]!.testBit j
  else if i < 6 then (runs[j-6]!).1.testBit i
  else if j < 6 then (runs[i-6]!).2.testBit j
  else false

-- The available-vertex mask prevents repeats, and the required mask forces
-- every designated run into the cycle before it can close.
def extendCycle (adj : Array Nat) (root last free required : Nat) : Nat → Nat
  | 0 => if free &&& required == 0 && adj[last]!.testBit root then 1 else 0
  | d+1 =>
    let close := if free &&& required == 0 && adj[last]!.testBit root then 1 else 0
    let allowed := free &&& adj[last]!
    close + ((List.range adj.size).filter (allowed.testBit ·) |>.map fun j =>
      extendCycle adj root j (free ^^^ (2^j)) required d).sum

def count (side : Bool) (flip : Option (Nat × Nat)) (runs : List Run) : Nat :=
  let n := 6+runs.length
  let vertices := List.range n
  let adj := (vertices.map fun i =>
    ((vertices.filter (arc side flip runs i)).map (2^·)).sum).toArray
  if runs.isEmpty then
    ((List.range 6).map fun i => extendCycle adj i i (64-2^(i+1)) 0 5).sum
  else extendCycle adj 6 6 (2^n-1-64) (2^n-64) (n-1)

def delta (s : Bool) (r : List Run) : Int :=
  ((flips.map fun e => (count s (some e) r : Int)).sum) - 5*(count s none r : Int)

theorem core : delta true [] = -14 ∧ delta false [] = -12 := by native_decide

theorem oneRun : types.all (fun r =>
    [true,false].all (fun s => delta s [r] ≤ -4)) = true := by native_decide

theorem twoRuns : types.zipIdx.all (fun (r,i) =>
    (types.drop i).all (fun t => [true,false].all (fun s => delta s [r,t] ≤ 0))) = true := by
  native_decide

-- Each step goes to the next terminal. true marks a direct terminal edge;
-- false marks a detour through a nonempty exterior run. Shore true is B.
structure Step where
  nextB : Bool
  direct : Bool

def valid (b : Bool) : List Step → Prop
  | [] => True
  | s :: tail => (b = true → s.nextB = false → s.direct = true) ∧ valid s.nextB tail

def finalB (b : Bool) : List Step → Bool
  | [] => b
  | s :: tail => finalB s.nextB tail

def tally (test : Bool → Step → Bool) (b : Bool) : List Step → Nat
  | [] => 0
  | s :: tail => (if test b s then 1 else 0) + tally test s.nextB tail

theorem flow (b : Bool) (steps : List Step) :
    tally (fun i s => !i && s.nextB) b steps + b.toNat =
    tally (fun i s => i && !s.nextB) b steps + (finalB b steps).toNat := by
  induction steps generalizing b with
  | nil => rfl
  | cons s rest ih =>
    have h := ih s.nextB
    cases b <;> cases s <;> rename_i next direct <;> cases next <;>
      simp [tally,finalB] at * <;> omega

theorem directBudget (b : Bool) (steps : List Step) (ok : valid b steps) :
    tally (fun i s => !i && s.nextB && s.direct) b steps +
      tally (fun i s => i && !s.nextB) b steps ≤ (steps.filter Step.direct).length := by
  induction steps generalizing b with
  | nil => simp [tally]
  | cons s rest ih =>
    obtain ⟨h, more⟩ := ok
    have bound := ih s.nextB more
    cases b <;> cases s <;> rename_i next direct <;> cases next <;> cases direct <;>
      simp_all [tally,List.filter_cons] <;> omega

theorem directSubset (b : Bool) (steps : List Step) :
    tally (fun i s => !i && s.nextB && s.direct) b steps ≤
    tally (fun i s => !i && s.nextB) b steps := by
  induction steps generalizing b with
  | nil => simp [tally]
  | cons s rest ih =>
    have h := ih s.nextB
    cases b <;> cases s <;> rename_i next direct <;> cases next <;> cases direct <;>
      simp_all [tally] <;> omega

theorem highRuns (b : Bool) (steps : List Step) (ok : valid b steps)
    (closed : finalB b steps = b) (six : steps.length ≤ 6)
    (many : 5 ≤ (steps.filter (fun s => !s.direct)).length) :
    tally (fun i s => !i && s.nextB && s.direct) b steps = 0 := by
  have balance := flow b steps
  rw [closed] at balance
  have budget := directBudget b steps ok
  have sub := directSubset b steps
  have partition : (steps.filter Step.direct).length +
      (steps.filter (fun s => !s.direct)).length = steps.length := by
    clear balance budget sub ok closed six many
    induction steps with
    | nil => rfl
    | cons s t ih => cases h : s.direct <;> simp [List.filter_cons,h] <;> omega
  omega

#print axioms core
#print axioms oneRun
#print axioms twoRuns
#print axioms highRuns
end Adam.FiveFork
