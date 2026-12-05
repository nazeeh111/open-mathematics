import Lean

/-! Exact oriented incidence and volume certificates for the 283-point hull.
The comparison point is the barycenter of labels 0,1,2,3. Its coordinates
are kept multiplied by four throughout. Run Lean 4.19 from this directory. -/
namespace TraceableCoverOrientation
open Lean

abbrev P := Int × Int × Int
abbrev Cell := List Nat

elab "traceableOrientation%" : term => do
  let jp ← IO.ofExcept (Json.parse (← IO.FS.readFile "../factors/traceable-cover-coordinates.json"))
  let jm ← IO.ofExcept (Json.parse (← IO.FS.readFile "../factors/terminal-cycle.json"))
  let ps : List (List Int) ← IO.ofExcept (fromJson? jp)
  let points ← ps.mapM fun row => match row with
    | [a,b,c] => pure (a,b,c)
    | _ => throwError "expected integer triple"
  let fs : List Cell ← IO.ofExcept (jm.getObjValAs? _ "facets")
  let ts : List Cell ← IO.ofExcept (jm.getObjValAs? _ "cycle")
  let blocks := (List.range ((points.length+15)/16)).map (fun j => (points.drop (16*j)).take 16)
  pure (toExpr (blocks,fs,ts))

def dataSet : List (List P) × List Cell × List Cell := traceableOrientation%
def points := dataSet.1.flatten
def facets := dataSet.2.1
def cells := dataSet.2.2
def pt (i : Nat) := (dataSet.1.getD (i/16) []).getD (i%16) (0,0,0)
def sub (u v : P) : P := (u.1-v.1, u.2.1-v.2.1, u.2.2-v.2.2)
def add (u v : P) : P := (u.1+v.1, u.2.1+v.2.1, u.2.2+v.2.2)
def four (u : P) : P := (4*u.1, 4*u.2.1, 4*u.2.2)
def det (u v w : P) : Int :=
  (u.2.1*v.2.2-u.2.2*v.2.1)*w.1 + (u.2.2*v.1-u.1*v.2.2)*w.2.1 +
    (u.1*v.2.1-u.2.1*v.1)*w.2.2

def volume : Cell → Int
  | [a,b,c,d] => det (sub (pt b) (pt a)) (sub (pt c) (pt a)) (sub (pt d) (pt a))
  | _ => 0
def center4 := add (add (pt 0) (pt 1)) (add (pt 2) (pt 3))
def toCenter4 : Cell → Int
  | [a,b,c] => det (sub (pt b) (pt a)) (sub (pt c) (pt a)) (sub center4 (four (pt a)))
  | _ => 0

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

/-- On triangle labels below 512 this is their three-digit base-512 encoding. -/
def key (c : Cell) := c.foldl (fun n v => 512*n+v) 0

theorem face_key_injective {a b c x y z : Nat} (hb : b < 512) (hc : c < 512)
    (hy : y < 512) (hz : z < 512) (h : key [a,b,c] = key [x,y,z]) :
    [a,b,c] = [x,y,z] := by
  simp [key] at h
  have ha : a = x := by omega
  have hby : b = y := by omega
  have hcz : c = z := by omega
  simp [ha,hby,hcz]

/-- A positive tetrahedron induces alternating signs on its four faces in
omitted-vertex order. A negatively ordered tetrahedron reverses those signs. -/
def tetFaces (c : Cell) (d : Int) : List (Nat × Bool) :=
  c.zipIdx.map (fun (v,i) => (key (c.erase v), decide (0 < d) == (i % 2 == 0)))

def tetDet := cells.map volume
def boundaryDet := facets.map toCenter4
def oriented := (cells.zipWith tetFaces tetDet).flatten
def outer := facets.zipWith (fun f d => (key f, decide (d < 0))) boundaryDet
def side (s : Bool) (xs : List (Nat × Bool)) := (xs.filter (fun z => z.2 == s)).map Prod.fst

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- The evaluator only proposes literal caches. Each is proved equal to the
original arithmetic expression by a separate kernel computation. -/
elab "cachedDets% " t:term : term => do
  let ty := mkApp (.const ``List [.zero]) (.const ``Int [])
  let value ← unsafe Elab.Term.evalTerm (List Int) ty t
  pure (toExpr value)
private def tetCache : List Int := cachedDets% tetDet
private def boundaryCache : List Int := cachedDets% boundaryDet
private theorem tets_eq : tetDet = tetCache := by decide +kernel
private theorem faces_eq : boundaryDet = boundaryCache := by decide +kernel

theorem lookup_correct : (List.range 283).map pt = points := by decide +kernel
theorem nondegenerate : points.length = 283 ∧ volume [0,1,2,3] = 61294554454026947311220869227 ∧
    tetDet.all (· != 0) = true ∧ boundaryDet.all (· != 0) = true := by
  rw [tets_eq,faces_eq]
  decide +kernel

private theorem perm_of_radix {a b : List Nat} (h : radix 27 a = radix 27 b) : a.Perm b := by
  exact (radix_perm 27 a).symm.trans (h ▸ radix_perm 27 b)

/-- Moving negative incidences across the equality avoids signed multiset
notation. With the verified face multiplicities, every internal face cancels
and each boundary face is oriented away from the specified interior point. -/
theorem oriented_boundary : (side true oriented ++ side false outer).Perm
    (side false oriented ++ side true outer) := by
  unfold oriented outer
  rw [tets_eq,faces_eq]
  apply perm_of_radix
  decide +kernel

theorem exact_volume : (tetDet.map Int.natAbs).sum = 7841488526712060739055173703839 ∧
    (boundaryDet.map Int.natAbs).sum = 4 * (tetDet.map Int.natAbs).sum := by
  rw [tets_eq,faces_eq]
  decide +kernel

#print axioms nondegenerate
#print axioms oriented_boundary
#print axioms exact_volume
end TraceableCoverOrientation
