import Std

/-!
# Propagating marked requests at a five-sided opening

The proof concerns the matching operation. A route is a list of pairs
of distinct sides, normalized in increasing order. A profile is a
predicate on routes. We identify a list of demands met exactly when all
formal sequences of two-sector additions followed by one triangle realize
all eight quadrangular requests.

The port contraction is adapted from the companion ForestContexts file.
The labeled triangles and the tests of the inverse demands are specific
to this theorem. Geometry and the disk decomposition are separate.
-/

namespace PentagonalTransfer

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

abbrev Edge := Nat × Nat
abbrev Route := List Edge
abbrev Table := List Route
abbrev Profile := Route → Prop

def order (a b : Nat) : Edge := if a < b then (a,b) else (b,a)

def insertEdge (e : Edge) : Route → Route
  | [] => [e]
  | t :: ts =>
      if e.1 ≤ t.1 then e :: t :: ts else t :: insertEdge e ts

def normalize (r : Route) : Route :=
  r.foldr (fun e t => insertEdge (order e.1 e.2) t) []

def contract (r : Route) (v : Nat) : Option Route :=
  let nbrs := r.filterMap fun e =>
    if e.1 == v then some e.2 else if e.2 == v then some e.1 else none
  match nbrs with
  | [] => some r
  | [a,b] =>
      if a == b then none
      else some ((a,b) :: r.filter (fun e => e.1 != v && e.2 != v))
  | _ => none

def finish (s : Route) (internal : List Nat) : Option Route := do
  let t ← internal.foldlM contract s
  return normalize t

def tri (a b c : Nat) : Table := [[(a,b)],[(a,c)],[(b,c)]]

def four : Table := [
  [(0,1)],[(0,2)],[(0,3)],[(1,2)],[(1,3)],[(2,3)],
  [(0,1),(2,3)],[(0,3),(1,2)]]

def doubles : Table := [
  [(0,1),(2,3)],[(0,1),(2,4)],[(0,1),(3,4)],[(0,2),(3,4)],
  [(0,3),(1,2)],[(0,4),(1,2)],[(0,4),(1,3)],[(0,4),(2,3)],
  [(1,2),(3,4)],[(1,4),(2,3)]]

def five : Table := doubles ++ [
  [(0,1)],[(0,2)],[(0,3)],[(0,4)],[(1,2)],
  [(1,3)],[(1,4)],[(2,3)],[(2,4)],[(3,4)]]

def sides := [0, 1, 2, 3, 4]

def early : List Table :=
  doubles.map (fun s => [s]) ++ sides.flatMap fun x =>
    let ps := [1,2,3,4].map fun k => (x+k)%5
    (ps.zip ps.tail).map fun z => [[order x z.1], [order x z.2]]

def demands : List Table :=
  early ++ sides.map fun x => [[order x ((x+1)%5)], [order x ((x+4)%5)]]

/-- The left internal label is 5, the right one 6. -/
def images (pair : Bool) (i : Nat) (r : Route) : Table :=
  let j := (i+1)%5
  let label := fun k =>
    if k == i then 5 else if k == j then 6
    else if pair then k else ((k+5-i)%5)-1
  let s := r.map fun e => (label e.1, label e.2)
  if pair then
    (tri i 5 7).flatMap fun a =>
      (tri j 6 7).filterMap fun b => finish (s ++ a ++ b) [5,6,7]
  else
    (tri 0 5 6).filterMap fun a => finish (s ++ a) [5,6]

def applyOp (pair : Bool) (i : Nat) (T : Profile) : Profile :=
  fun t => ∃ s ∈ five, T s ∧ t ∈ images pair i s

def pre (pair : Bool) (i : Nat) (target : Table) : Table :=
  five.filter fun s => (images pair i s).any fun t => decide (t ∈ target)

def serves (T : Profile) (d : Table) : Prop := ∃ s ∈ d, T s

def meets (T : Profile) (ds : List Table) : Prop := ∀ d ∈ ds, serves T d

def finishDemands := four.map (fun s => [s])

theorem pre_correct (pair : Bool) (i : Nat) (T : Profile) (d : Table) :
    serves T (pre pair i d) ↔ serves (applyOp pair i T) d := by
  unfold serves pre
  constructor
  · rintro ⟨s, hs, good⟩
    simp only [List.mem_filter, List.any_eq_true, decide_eq_true_eq] at hs
    rcases hs with ⟨h, t, a, b⟩
    exact ⟨t,b,s,h,good,a⟩
  · rintro ⟨t, ht, s, hs, good, e⟩
    refine ⟨s, ?_, good⟩
    simp only [List.mem_filter, List.any_eq_true, decide_eq_true_eq]
    exact ⟨hs,t,e,ht⟩

def allPre (pair : Bool) (targets : List Table) : List Table :=
  sides.flatMap fun i => targets.map (pre pair i)

theorem allPre_correct (pair : Bool) (targets : List Table) (T : Profile) :
    meets T (allPre pair targets) ↔
    ∀ i ∈ sides, meets (applyOp pair i T) targets := by
  constructor
  · intro h i hi d hd
    apply (pre_correct pair i T d).mp
    exact h _ (List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨d,hd,rfl⟩⟩)
  · intro h a ha
    rcases List.mem_flatMap.mp ha with ⟨i, hi, b⟩
    rcases List.mem_map.mp b with ⟨d,hd,rfl⟩
    exact (pre_correct pair i T d).mpr (h i hi d hd)

def implies (l r : List Table) : Bool :=
  r.all fun d => l.any fun c => c.all fun s => decide (s ∈ d)

theorem transport {l r : List Table} (check : implies l r = true)
    {T : Profile} (h : meets T l) : meets T r := by
  intro d hd
  have e := List.all_eq_true.mp check d hd
  rcases List.any_eq_true.mp e with ⟨c,hc,incl⟩
  rcases h c hc with ⟨s,hs,good⟩
  exact ⟨s,of_decide_eq_true (List.all_eq_true.mp incl s hs),good⟩

def equivalent (l r : List Table) : Bool := implies l r && implies r l

theorem final_check :
    equivalent early (allPre false finishDemands) = true := by decide

theorem next_check :
    equivalent demands (early ++ allPre true early) = true := by decide

theorem stability_check :
    implies demands (allPre true demands) = true := by decide

theorem counts : early.length = 25 ∧ demands.length = 30 := by decide

theorem final_iff (T : Profile) :
    meets T early ↔ ∀ i ∈ sides, meets (applyOp false i T) finishDemands := by
  rw [← allPre_correct]
  exact ⟨transport (Bool.and_eq_true_iff.mp final_check).1,
         transport (Bool.and_eq_true_iff.mp final_check).2⟩

theorem next_iff (T : Profile) :
    meets T demands ↔ meets T early ∧ ∀ i ∈ sides, meets (applyOp true i T) early := by
  rw [← allPre_correct]
  have eq : meets T demands ↔ meets T (early ++ allPre true early) :=
    ⟨transport (Bool.and_eq_true_iff.mp next_check).1,
      transport (Bool.and_eq_true_iff.mp next_check).2⟩
  rw [eq]
  constructor
  · intro h
    exact ⟨fun d hd => h d (List.mem_append.mpr (.inl hd)),
           fun d hd => h d (List.mem_append.mpr (.inr hd))⟩
  · rintro ⟨l,r⟩ d hd
    exact (List.mem_append.mp hd).elim (l d) (r d)

def run (T : Profile) : List Nat → Profile
  | [] => T
  | i :: is => run (applyOp true i T) is

theorem stable (T : Profile) (h : meets T demands) (seq : List Nat)
    (valid : ∀ i ∈ seq, i ∈ sides) : meets (run T seq) demands := by
  induction seq generalizing T with
  | nil => exact h
  | cons i is ih =>
    apply ih
    · exact (allPre_correct true demands T).mp (transport stability_check h)
        i (valid i (by simp))
    · intro j hj
      exact valid j (by simp [hj])

theorem exact_criterion (T : Profile) :
    meets T demands ↔ ∀ seq : List Nat, (∀ i ∈ seq, i ∈ sides) →
      ∀ j ∈ sides, meets (applyOp false j (run T seq)) finishDemands := by
  constructor
  · intro h seq valid
    exact (final_iff _).mp ((next_iff _).mp (stable T h seq valid)).1
  · intro h
    apply (next_iff _).mpr
    constructor
    · exact (final_iff T).mpr (h [] (by simp))
    · intro i hi
      exact (final_iff _).mpr (h [i] (by simp [hi]))

#print axioms pre_correct
#print axioms allPre_correct
#print axioms final_check
#print axioms next_check
#print axioms stability_check
#print axioms counts
#print axioms stable
#print axioms exact_criterion

end PentagonalTransfer
