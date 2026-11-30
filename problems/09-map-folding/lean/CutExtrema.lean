import Std

/-!
Finite certificate for the nine-column extremal-cut obstruction.
Ranks and cut counts are bottom to top, and cells use zero-based row-major IDs.
-/

namespace MapFolding.CutExtrema

def upper : List Nat :=
  [0,6,7,16,17,8,15,1,4,13,10,11,12,3,2,9,14,5]

def lower : List Nat :=
  [24,26,25,16,17,15,22,13,10,11,12,21,20,19,18,9,14,23]

private def n : Nat := 9
private def oldSize : Nat := 2*n
private def columns : List Nat := List.range n
private def possibleCuts : List Nat := List.range (oldSize+1)

private def chain : List Nat :=
  (lower.filter (· ≥ oldSize)).map (· - oldSize)

private def chainEdges : List (Nat × Nat) := chain.zip chain.tail

private def initialDomains : List (List Nat) :=
  columns.map fun col =>
    let gap := (lower.take (lower.idxOf (oldSize+col))).countP (· < oldSize)
    possibleCuts.filter fun cut => (upper.take cut).countP (· ≥ n) == gap

private def upperFaces : Array (Array (List Nat)) :=
  let pages := (List.range 2).map fun page =>
    possibleCuts.map fun cut =>
      (List.range oldSize).filter fun v =>
        v % n + 1 < n && v % n % 2 == page &&
        let a := upper.idxOf v
        let b := upper.idxOf (v+1)
        min a b < cut && cut ≤ max a b
  (pages.map List.toArray).toArray

private def neighbors (a b : Nat) : Bool :=
  chainEdges.contains (a,b) || chainEdges.contains (b,a) || a+1 == b || b+1 == a

private def compatible (a i b j : Nat) : Bool :=
  (!chainEdges.contains (a,b) || i ≤ j) &&
  (!chainEdges.contains (b,a) || j ≤ i) &&
  (!(a+1 == b || b+1 == a) ||
    upperFaces[min a b % 2]![i]! == upperFaces[min a b % 2]![j]!)

/-- One simultaneous arc-consistency round. Each cut must have a support
in every neighbor's current domain. -/
private def round (domains : List (List Nat)) : List (List Nat) :=
  (columns.zip domains).map fun (v, choices) =>
    choices.filter fun x =>
      (columns.zip domains).all fun (w, supports) =>
        !neighbors v w || supports.any (fun y => compatible v x w y)

private def closure : Nat → List (List Nat) → List (List Nat)
  | 0, domains => domains
  | fuel+1, domains =>
    let next := round domains
    if next == domains then domains else closure fuel next

def domains : List (List Nat) :=
  [[13,14,15],[13,14,15],[13,14,15],[13,14],[8,9],[17,18],[0,1,2],[0,1,2,3],[0,1,2,3]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The domains arise by pruning from the input strips and are a fixed point. -/
theorem computed_arc_consistency : closure 12 initialDomains = domains ∧ round domains = domains := by
  decide

private def restrictToExtrema (choices : List Nat) : List Nat :=
  [choices.head!, choices.getLast!]

private def search (assigned : List (Nat × Nat)) : List (Nat × List Nat) → Bool
  | [] => true
  | (v, choices) :: rest =>
    choices.any fun x =>
      assigned.all (fun (w,y) => !neighbors v w || compatible v x w y) &&
        search ((v,x) :: assigned) rest

private theorem search_complete (choose : Nat → Nat) (scope : Nat → Prop)
    (agrees : ∀ v w, scope v → scope w →
      (!neighbors v w || compatible v (choose v) w (choose w)) = true)
    (assigned : List (Nat × Nat)) (pending : List (Nat × List Nat))
    (known : ∀ v x, (v,x) ∈ assigned → scope v ∧ choose v = x)
    (allowed : ∀ v choices, (v,choices) ∈ pending → scope v ∧ choose v ∈ choices) :
    search assigned pending = true := by
  induction pending generalizing assigned with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨v, choices⟩
    have ⟨inScope, inDomain⟩ := allowed v choices (by simp)
    rw [search, List.any_eq_true]
    refine ⟨choose v, inDomain, ?_⟩
    simp only [Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      rintro ⟨w,y⟩ mem
      obtain ⟨wScope, h⟩ := known w y mem
      simpa only [h] using agrees v w inScope wScope
    · apply ih
      · intro w y mem
        rcases List.mem_cons.mp mem with equal | prior
        · cases equal
          exact ⟨inScope, rfl⟩
        · exact known w y prior
      · intro w ds mem
        exact allowed w ds (List.mem_cons_of_mem _ mem)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Exhausting every assignment to the smallest and largest surviving cuts
finds no compatible result. -/
theorem extrema_infeasible :
    search [] (columns.zip (domains.map restrictToExtrema)) = false := by
  decide

def extremes : List (Nat × List Nat) := columns.zip (domains.map restrictToExtrema)

/-- No function choosing a stored extremum for each column can satisfy
the chain and page constraints. -/
theorem no_extreme_assignment (choose : Nat → Nat)
    (allowed : ∀ v choices, (v, choices) ∈ extremes → choose v ∈ choices)
    (agrees : ∀ v w, (∃ ds, (v, ds) ∈ extremes) → (∃ ds, (w, ds) ∈ extremes) →
      (!neighbors v w || compatible v (choose v) w (choose w)) = true) : False := by
  have ok := search_complete choose (fun v => ∃ ds, (v, ds) ∈ extremes)
    agrees [] extremes (by simp) (fun v ds mem => ⟨⟨ds, mem⟩, allowed v ds mem⟩)
  have bad : search [] extremes = false := extrema_infeasible
  rw [bad] at ok
  contradiction

def witnessCuts : List Nat := [13,13,13,13,9,17,2,2,2]

def witnessStack : List Nat :=
  possibleCuts.flatMap fun cut =>
    ((chain.filter fun v => witnessCuts[v]! == cut).map (· + oldSize)) ++
      (upper[cut]?.toList)

private def hinges : List (Nat × Nat × Nat) :=
  (List.range (3*n)).flatMap fun v =>
    (if v % n + 1 < n then [(v,v+1,v % n % 2)] else []) ++
      (if v < oldSize then [(v,v+n,2 + v/n % 2)] else [])

private def noncrossing (order : List Nat) : Bool :=
  let edges := hinges.map fun (a,b,page) =>
    (min (order.idxOf a) (order.idxOf b), max (order.idxOf a) (order.idxOf b), page)
  edges.all fun (a,b,p) => edges.all fun (c,d,q) =>
    p != q || !(a < c && c < b && b < d || c < a && a < d && d < b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The exhibited cuts produce a permutation with both given projections
and no same-side crease crossings. -/
theorem witness_valid :
    ((List.range (3*n)).all fun v => witnessStack.count v == 1) = true ∧
    witnessStack.length = 3*n ∧
    witnessStack.filter (· < oldSize) = upper ∧
    witnessStack.filter (· ≥ n) = lower ∧
    noncrossing witnessStack = true := by
  decide

end MapFolding.CutExtrema
