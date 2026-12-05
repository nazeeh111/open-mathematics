import Std

namespace ThreeStarRepair

abbrev Cell := List Nat
abbrev Point := Int × Int × Int

/-- Labels 0,...,12 stand for u,a,b,c,X,Y,Z,A,B,C,t,l,r. -/
def point : Nat → Point
  | 0 => (200,200,200) | 1 => (0,0,0) | 2 => (600,0,0) | 3 => (0,600,0)
  | 4 => (1500,-600,100) | 5 => (-300,1500,100) | 6 => (-600,-300,100)
  | 7 => (300,-309,65) | 8 => (607,303,66) | 9 => (-311,609,67)
  | 10 => (452,-457,101) | 11 => (721,-285,135) | _ => (18,-185,134)

def sub (a b : Point) : Point := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)
def det (a b c : Point) : Int := a.1*(b.2.1*c.2.2-b.2.2*c.2.1)
  - a.2.1*(b.1*c.2.2-b.2.2*c.1) + a.2.2*(b.1*c.2.1-b.2.1*c.1)
def orient : Cell → Int
  | [i,j,k,l] => det (sub (point j) (point i)) (sub (point k) (point i))
      (sub (point l) (point i))
  | _ => 0
def combos : Nat → List Nat → List Cell
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1,a::l => ((combos n l).map (a :: ·)) ++ combos (n+1) l

theorem combos_complete {s l : List Nat} (h : s.Sublist l) : s ∈ combos s.length l := by
  induction h with
  | slnil => decide
  | @cons s l c h ih =>
    cases s with
    | nil => simp [combos]
    | cons x xs => exact List.mem_append_right _ ih
  | cons₂ c h ih => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def vertices := List.range 13
def strictFace (f : Cell) : Bool :=
  let signs := (vertices.filter (fun v => !f.contains v)).map (fun v => orient (f++[v]))
  signs.all (· > 0) || signs.all (· < 0)
def hull := (combos 3 vertices).filter strictFace
def old : List Cell := [[0,1,2,3],[0,1,2,4],[0,1,3,6],[0,1,4,7],[0,1,6,7],[0,2,3,5],[0,2,4,8],[0,2,5,8],[0,3,5,9],[0,3,6,9],[0,4,5,8],[0,4,7,10],[0,4,10,11],[0,5,6,9],[0,6,7,10],[0,6,10,12]]
def fixed := old.filter (fun t => !([1,2,3] : List Nat).any t.contains)
def fiveSets := combos 5 vertices
def first : List Nat := [0,1,2,4,7]
def second : List Nat := [0,2,4,7,8]
def firstMoves : List Cell := [first,[0,1,3,6,9],[0,2,3,5,8]]

/-- Positive and negative parts of the signed determinant circuit. In general
position the two triangulations use the omissions of opposite sign classes. -/
def circuit (s : List Nat) : List (Cell × Int) :=
  s.zipIdx.map fun (v,i) =>
    let t := s.erase v
    (t,if i%2==0 then orient t else -(orient t))
def legal (mesh : List Cell) (s : Cell) : Bool :=
  let terms := circuit s
  let removed := terms.filter (fun (c,_) => mesh.contains c)
  let to' := terms.filter (fun (c,_) => !mesh.contains c)
  (removed.length == 2 || removed.length == 3) &&
    removed.all (fun (c,_) => !fixed.contains c) &&
    ((removed.all (fun z => z.2 > 0) && to'.all (fun z => z.2 < 0)) ||
     (removed.all (fun z => z.2 < 0) && to'.all (fun z => z.2 > 0)))
def change (mesh : List Cell) (s : Cell) : List Cell :=
  let toggle := (circuit s).map Prod.fst
  mesh.filter (fun c => !toggle.contains c) ++ toggle.filter (fun c => !mesh.contains c)
def trace1 := change old first
def trace2 := change trace1 second

def route : List Cell := [
  [0,4,10,11],
  [0,4,7,10],
  [0,4,7,8],
  [0,4,5,8],
  [0,2,5,8],
  [0,2,7,8],
  [2,4,7,8],
  [1,2,4,7],
  [0,1,2,7],
  [0,1,2,3],
  [0,2,3,5],
  [0,3,5,9],
  [0,5,6,9],
  [0,3,6,9],
  [0,1,3,6],
  [0,1,6,7],
  [0,6,7,10],
  [0,6,10,12]]
def share (c d : Cell) := (c.filter d.contains).length == 3
def adjacent (m : List Cell) (a b : Nat) := share (m.getD a []) (m.getD b [])
def links (m : List Cell) := (List.range m.length).map fun i =>
  (List.range m.length).filter (adjacent m i)
def walk (m : List Cell) : List Nat → Prop
  | a::b::rest => adjacent m a b = true ∧ walk m (b::rest)
  | _ => True
/-- Intersect the neighbor row with unused indices at each recursive step. -/
def search (rows : List (List Nat)) : Nat → List Nat → List Nat → Bool
  | 0, _, _ => true
  | k+1, next, unused => next.any (fun v => unused.contains v &&
    search rows k (rows.getD v []) (unused.erase v))

private theorem row_spec (m : List Cell) (a b : Nat) (ha : a < m.length)
    (hb : b < m.length) (h : adjacent m a b = true) : b ∈ (links m).getD a [] := by
  simp [links,List.getD,ha,hb,h]
private theorem found {m : List Cell} {w l next : List Nat}
    (perm : w.Perm l) (bound : ∀ v ∈ l, v < m.length)
    (hw : walk m w) (entry : ∀ a t, w = a::t → a ∈ next) :
    search (links m) w.length next l = true := by
  induction w generalizing l next with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.cons_perm_iff_perm_erase.mp perm
    have ba := bound a ha
    simp only [List.length_cons,search,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem]
    refine ⟨a,entry a t rfl,ha,ih ht (fun v hv => bound v (List.mem_of_mem_erase hv)) ?_ ?_⟩
    · cases t with
      | nil => trivial
      | cons b rest => exact hw.2
    · rintro b rest rfl
      have bmem : b ∈ b::rest := by simp
      exact row_spec m a b ba (bound b (List.mem_of_mem_erase (ht.mem_iff.mp bmem))) hw.1

def existsPath (m : List Cell) :=
  search (links m) m.length (List.range m.length) (List.range m.length)
theorem no_order {m : List Cell} (fail : existsPath m = false) {w : List Nat}
    (p : w.Perm (List.range m.length)) : ¬walk m w := by
  intro hw
  have yes := found p (fun _ h => List.mem_range.mp h) hw
    (next := List.range m.length) (fun a t eq => by apply p.mem_iff.mp; simp [eq])
  have len : w.length = m.length := by simpa using p.length_eq
  rw [len] at yes
  change existsPath m = true at yes
  simp [fail] at yes

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem fixture : (combos 4 vertices).all (fun c => orient c != 0) = true ∧
    hull.length = 22 ∧ vertices.all (fun v => hull.any (·.contains v)) = true ∧
    (hull.filter (fun f => !f.contains 0)).map (0 :: ·) = old ∧ old.length = 16 ∧ fixed.length = 6 := by decide +kernel

theorem genuine_first_moves : fiveSets.filter (legal old) = firstMoves := by decide +kernel

theorem repaired : legal old first = true ∧ legal trace1 second = true ∧
    route.Perm trace2 ∧ route.Nodup ∧ route.length = 18 ∧
    (route.zipWith share (route.drop 1)).all id = true ∧
    fixed.all route.contains = true := by decide +kernel

theorem negative : existsPath old = false ∧
    firstMoves.all (fun s => !existsPath (change old s)) = true := by decide +kernel

theorem one_move_fails {s : Cell} (labels : s.Sublist vertices) (size : s.length = 5)
    (move : legal old s = true) {w : List Nat}
    (perm : w.Perm (List.range (change old s).length)) : ¬walk (change old s) w := by
  apply no_order _ perm
  have h := combos_complete labels
  rw [size] at h
  have mem := List.mem_filter.mpr ⟨show s ∈ fiveSets from h,move⟩
  rw [genuine_first_moves] at mem
  simpa using List.all_eq_true.mp negative.2 s mem

#print axioms fixture
#print axioms genuine_first_moves
#print axioms repaired
#print axioms one_move_fails
end ThreeStarRepair
