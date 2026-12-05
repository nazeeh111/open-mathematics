import Lean

/- Run from this directory with Lean 4.19. The JSON is embedded at elaboration.
Every theorem is checked by the kernel on the resulting closed data. -/
namespace ParallelRoundWitness
open Lean

abbrev Cell := List Nat
abbrev Move := List Cell × List Cell

private def input := "../factors/two-parallel-rounds.json"
elab "parallelData%" : term => do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile input))
  let fs : List Cell ← IO.ofExcept (j.getObjValAs? _ "facets")
  let q : Nat ← IO.ofExcept (j.getObjValAs? _ "apex")
  let raw : Array (Array Json) ← IO.ofExcept (j.getObjValAs? _ "rounds")
  let rs ← raw.toList.mapM fun row => row.toList.mapM fun move => do
    let old : List Cell ← IO.ofExcept (move.getObjValAs? _ "old")
    let added : List Cell ← IO.ofExcept (move.getObjValAs? _ "new")
    pure (old,added)
  let path : List Cell ← IO.ofExcept (j.getObjValAs? _ "path")
  pure (toExpr (fs,q,rs,path))

def data351 : List Cell × Nat × List (List Move) × List Cell := parallelData%
def facets := data351.1
def apex := data351.2.1
def rounds := data351.2.2.1
def path := data351.2.2.2

private def insertVertex (x : Nat) : Cell → Cell
  | [] => [x]
  | y::ys => if x≤y then x::y::ys else y::insertVertex x ys
def initial := (facets.filter (fun f => !f.contains apex)).map (insertVertex apex)

def overlap (x y : Cell) := x.filter y.contains
def containsFace (c f : Cell) := f.all c.contains
def round1 := rounds.getD 0 []
def round2 := rounds.getD 1 []
def removed (r : List Move) := r.flatMap Prod.fst
def added (r : List Move) := r.flatMap Prod.snd
def applyRound (mesh : List Cell) (r : List Move) :=
  mesh.filter (fun t => !(removed r).contains t) ++ added r
def middle := applyRound initial round1
def finalMesh := applyRound middle round2

/-- The two removed cells share a nonboundary face whose three edges belong
to boundary facets. The new edge is absent, and the three replacement cells
are exactly the joins of that edge with the three sides of the shared face. -/
def moveOK (mesh : List Cell) (m : Move) : Bool := match m.1 with
  | [x,y] =>
    let seam := overlap x y
    let axis := x.filter (fun i => !y.contains i) ++ y.filter (fun i => !x.contains i)
    let sides := seam.map (fun i => seam.erase i)
    let newCells := sides.map (fun side => axis.foldr insertVertex side)
    mesh.contains x && mesh.contains y && seam.length == 3 && axis.length == 2 &&
      !(facets.contains seam) && sides.all (fun e => facets.any (containsFace · e)) &&
      mesh.all (fun c => !containsFace c axis) && decide (newCells.Perm m.2)
  | _ => false

def roundOK (mesh : List Cell) (r : List Move) : Prop :=
  r.all (moveOK mesh) = true ∧ (removed r).Nodup ∧ (added r).Nodup ∧
    (added r).all (fun c => !mesh.contains c) = true

def validLabels (k : Nat) (t : Cell) := t.length == k &&
  decide (t.Pairwise (· < ·)) && t.all (· < 351)
def shareTriangle (a b : Cell) := (overlap a b).length == 3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def key (c : Cell) := c.foldl (fun n v => 512*n+v) 0

private def increasing : List Nat → Bool
  | a :: b :: xs => a < b && increasing (b :: xs)
  | _ => true

private theorem distinct_keys (xs : List Nat) (h : increasing xs = true) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b tail =>
      simp only [increasing,Bool.and_eq_true,decide_eq_true_eq] at h
      have rest := ih h.2
      refine List.pairwise_cons.mpr ⟨?_,rest⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | ht
      · exact h.1
      · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp rest).1 _ ht)

private theorem distinct_of_increasing (xs : List Cell) (h : increasing (xs.map key) = true) :
    xs.Nodup := (List.pairwise_map.mp (distinct_keys _ h)).imp
      (fun a eq => Nat.ne_of_lt a (congrArg key eq))

/-- Independent of key injectivity: the recursive partitioning only reorders
the actual labeled cells. Equality of the reordered lists proves permutation. -/
private def radix : Nat → List (Nat × Cell) → List (Nat × Cell)
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [a] => [a]
  | k+1, a::b::rest =>
    let xs := a::b::rest
    let zero (v : Nat × Cell) := !(v.1.testBit k)
    radix k (xs.filter zero) ++ radix k (xs.filter (fun t => !zero t))

private theorem radix_perm (k : Nat) (xs : List (Nat × Cell)) : (radix k xs).Perm xs := by
  induction k generalizing xs with
  | zero => exact .refl _
  | succ k ih =>
    cases xs with
    | nil => exact .refl _
    | cons a tail =>
      cases tail with
      | nil => exact .refl _
      | cons b rest => exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

private def canonical (xs : List Cell) := (radix 36 (xs.map (fun c => (key c,c)))).map Prod.snd

private theorem canonical_perm (xs : List Cell) : (canonical xs).Perm xs := by
  simpa [canonical,List.map_map,Function.comp_def] using
    (radix_perm 36 (xs.map (fun c => (key c,c)))).map Prod.snd

theorem boundary : apex = 8 ∧ facets.length = 698 ∧ facets.Nodup ∧
    facets.all (validLabels 3) = true ∧
    (List.range 351).all (fun v => facets.any (fun f => f.contains v)) = true ∧
    initial.length = 686 := by
  refine ⟨by decide +kernel,by decide +kernel,distinct_of_increasing _ (by decide +kernel),
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem two_rounds : rounds.length = 2 ∧ round1.length = 4 ∧ round2.length = 4 ∧
    middle.length = 690 ∧ finalMesh.length = 694 := by decide +kernel

theorem first_valid : roundOK initial round1 := by unfold roundOK; decide +kernel
theorem second_valid : roundOK middle round2 := by unfold roundOK; decide +kernel

theorem covers_once : path.Perm finalMesh ∧ path.Nodup ∧ path.length = 694 ∧
    path.all (validLabels 4) = true := by
  have sorted : canonical path = canonical finalMesh := by decide +kernel
  have hp := canonical_perm path
  have unique : (canonical path).Nodup := distinct_of_increasing _ (by decide +kernel)
  refine ⟨hp.symm.trans ?_,hp.nodup_iff.mp unique,by decide +kernel,by decide +kernel⟩
  rw [sorted]
  exact canonical_perm _

theorem through_faces : (path.zipWith shareTriangle (path.drop 1)).all id = true := by
  decide +kernel

#print axioms boundary
#print axioms two_rounds
#print axioms first_valid
#print axioms second_valid
#print axioms covers_once
#print axioms through_faces
end ParallelRoundWitness
