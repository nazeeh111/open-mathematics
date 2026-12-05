import Lean

/-! Closed checks on the seed, decorated boundary and candidate tetrahedral
mesh. Invoke Lean 4.19 from this directory. -/
namespace TraceableCoverWitness
open Lean
abbrev Cell := List Nat

elab "traceableData%" : term => do
  let read (s : String) := do
    IO.ofExcept (Json.parse (← IO.FS.readFile ("../factors/" ++ s ++ ".json")))
  let s ← read "traceable-boundary-example"
  let b ← read "traceable-cover"
  let m ← read "terminal-cycle"
  let cells (j : Json) (k : String) : IO (List Cell) := IO.ofExcept (j.getObjValAs? _ k)
  let ids (j : Json) (k : String) : IO (List Nat) := IO.ofExcept (j.getObjValAs? _ k)
  let q : Nat ← IO.ofExcept (b.getObjValAs? _ "cone_apex")
  pure (toExpr (← cells s "facets", ← ids s "path", ← ids s "cover", ← ids s "nonendpoints",
    ← cells b "facets", ← ids b "path", ← ids b "groups", q, ← cells b "cone_paths",
    ← cells m "facets", ← cells m "cycle"))

def dataSet : List Cell × List Nat × List Nat × List Nat × List Cell × List Nat ×
    List Nat × Nat × List Cell × List Cell × List Cell := traceableData%
def seed := dataSet.1
def seedPath := dataSet.2.1
def cover := dataSet.2.2.1
def nominated := dataSet.2.2.2.1
def facets := dataSet.2.2.2.2.1
def path := dataSet.2.2.2.2.2.1
def groups := dataSet.2.2.2.2.2.2.1
def apex := dataSet.2.2.2.2.2.2.2.1
def paths := dataSet.2.2.2.2.2.2.2.2.1
def meshBoundary := dataSet.2.2.2.2.2.2.2.2.2.1
def cycle := dataSet.2.2.2.2.2.2.2.2.2.2

private def radix : Nat → List Nat → List Nat
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [a] => [a]
  | k+1, a::b::rest =>
    let xs := a::b::rest
    let zero (v : Nat) := !(v.testBit k)
    radix k (xs.filter zero) ++ radix k (xs.filter (fun t => !zero t))

private theorem radix_perm (k : Nat) (xs : List Nat) : (radix k xs).Perm xs := by
  induction k generalizing xs with
  | zero => exact .refl _
  | succ k ih =>
    cases xs with
    | nil => exact .refl _
    | cons a tail =>
      cases tail with
      | nil => exact .refl _
      | cons b rest => exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

def sorted := radix 36
def labels (n k : Nat) (c : Cell) := c.length == k && decide (c.Pairwise (· < ·)) && c.all (· < n)
def contact (k : Nat) (u v : Cell) := (u.filter v.contains).length == k
def walk (k : Nat) (w : List Cell) := (w.zipWith (contact k) w.tail).all id
def lookup (fs : List Cell) (w : List Nat) := w.map (fun i => fs[i]?.getD [])
def key (c : Cell) := c.foldl (fun n v => 512*n+v) 0
def ordered (s : List Nat) := s.zipWith (fun a b => decide (a < b)) s.tail |>.all id

private theorem ascend (s : List Nat) (h : ordered s = true) : s.Pairwise (· < ·) := by
  induction s with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      have hh : a < b ∧ ordered (b::t) = true := by simpa [ordered] using h
      have rest := ih hh.2
      refine List.pairwise_cons.mpr ⟨?_,rest⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hh.1
      · exact Nat.lt_trans hh.1 ((List.pairwise_cons.mp rest).1 _ hx)

private theorem unique_key (s : List Cell) (h : ordered (sorted (s.map key)) = true) : s.Nodup := by
  have pair := (ascend _ h).imp (fun l => Nat.ne_of_lt l)
  have nd := (radix_perm 36 (s.map key)).nodup_iff.mp pair
  exact (List.pairwise_map.mp nd).imp (fun h eq => h (congrArg key eq))

private theorem perm_sorted (s t : List Nat) (h : sorted s = t) : s.Perm t :=
  h ▸ (radix_perm 36 s).symm

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem seed_certificate : seed.length = 128 ∧ seed.Nodup ∧ seed.all (labels 66 3) = true ∧
    seedPath.Perm (List.range 128) ∧ walk 2 (lookup seed seedPath) = true ∧ cover.length = 31 ∧
    cover.all nominated.contains = true ∧
    (List.range 66).all (fun v => (lookup seed cover).any (·.contains v)) = true := by
  refine ⟨by decide +kernel, unique_key _ (by decide +kernel), by decide +kernel,
    perm_sorted _ _ (by decide +kernel), by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem boundary_certificate : facets.length = 562 ∧ facets.Nodup ∧ facets.all (labels 283 3) = true ∧
    path.Perm (List.range 562) ∧ walk 2 (lookup facets path) = true := by
  refine ⟨by decide +kernel, unique_key _ (by decide +kernel), by decide +kernel,
    perm_sorted _ _ (by decide +kernel), by decide +kernel⟩

def surviving := (List.range facets.length).filter (fun i => !(facets[i]?.getD []).contains apex)

theorem two_paths : apex = 69 ∧ paths.map List.length = [33,526] ∧
    paths.flatten.Perm surviving ∧ paths.all (fun p => walk 2 (lookup facets p)) = true := by
  refine ⟨by decide +kernel, by decide +kernel, perm_sorted _ _ (by decide +kernel), by decide +kernel⟩

theorem cycle_certificate : meshBoundary = facets ∧ cycle.length = 523 ∧ cycle.Nodup ∧
    cycle.all (labels 283 4) = true ∧ walk 3 cycle = true ∧
    contact 3 (cycle.getLast! ) (cycle.head!) = true := by
  refine ⟨by decide +kernel, by decide +kernel, unique_key _ (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- One patch on base triangle 012. Vertices 345 are its opposite
octahedral triple, and 6789 are tips on the four odd-mask triangles. -/
def coarse (mask : Nat) : Cell :=
  (List.range 3).map (fun i => if mask.testBit i then i+3 else i)
def majors : List Nat := [1,2,4,7]
def coarseIds := [1,2,3,4,5,6,7]
def sides (f : Cell) := f.map (fun v => f.erase v)
def children (m : Nat) : List Cell :=
  if majors.contains m then (sides (coarse m)).map (fun side => (6 + majors.idxOf m)::side)
  else [coarse m]
def patch := coarseIds.flatMap children

def insertLabel (x : Nat) : Cell → Cell
  | [] => [x]
  | a::t => if x ≤ a then x::a::t else a::insertLabel x t
def normalize (c : Cell) := c.foldr insertLabel []
def decorate (i : Nat) : List Nat :=
  let f := seed[i]?.getD []
  let start := 66 + 7 * (cover.idxOf i)
  let vertex (v : Nat) := if v < 3 then f[v]?.getD 999 else start + (v-3)
  let fs := if cover.contains i then patch.map (fun t => normalize (t.map vertex)) else [f]
  fs.map (fun c => 128 * key c + i)

theorem all_groups :
    groups.length = facets.length ∧ cover.Nodup ∧ ordered cover = true ∧
    groups.all (· < 128) = true ∧
    sorted ((List.range 128).flatMap decorate) =
      sorted (facets.zipWith (fun c i => 128 * key c + i) groups) := by
  decide +kernel

/-- Retaining every surviving base-edge contact gives an upper bound on
the exterior degree. For a base corner we count only leaves with no
exterior contact. For a private vertex the exterior base contacts survive. -/
def diskChecks (q : Nat) : Bool :=
  let fs := patch.filter (fun c => !c.contains q)
  let exits (c : Cell) := ((sides [0,1,2]).filter (fun e => e.all c.contains)).length
  let leaves := fs.filter (fun c => (q ≥ 3 || exits c == 0) && exits c + (fs.filter (contact 2 c)).length == 1)
  2 ≤ leaves.length && (fs.map exits).sum ≤ (if q < 3 then 1 else 3)

def tipChecks (q : Nat) : Bool :=
  let ms := coarseIds.filter (fun m => !(majors.contains m && 6 + majors.idxOf m == q))
  let survivingPatch := patch.filter (fun t => !t.contains q)
  let port (m : Nat) := (sides [0,1,2]).any (fun e => e.all (coarse m).contains)
  survivingPatch == ms.flatMap children &&
    (ms.filter majors.contains).length == 3 && (ms.filter (fun m => !majors.contains m)).length == 3 &&
    ms.all (fun a => (!port a || majors.contains a) && ms.all (fun b =>
      !(contact 2 (coarse a) (coarse b)) || majors.contains a != majors.contains b))

theorem patch_obstructions : (List.range 6).all diskChecks = true ∧
    [6,7,8,9].all tipChecks = true := by decide +kernel

/-- On a sorted face-key list, keep singly incident faces, discard
doubly incident faces and reject higher multiplicities. -/
def meshShell : List Nat → Option (List Nat)
  | [] => some []
  | [a] => some [a]
  | a::b::t => if a == b then
      if t.head? == some a then none else meshShell t
    else (meshShell (b::t)).map (a::·)

theorem mesh_incidence :
    meshShell (sorted ((cycle.flatMap sides).map key)) = some (sorted (facets.map key)) := by
  decide +kernel

#print axioms mesh_incidence
#print axioms all_groups
#print axioms patch_obstructions
#print axioms seed_certificate
#print axioms boundary_certificate
#print axioms two_paths
#print axioms cycle_certificate
end TraceableCoverWitness
