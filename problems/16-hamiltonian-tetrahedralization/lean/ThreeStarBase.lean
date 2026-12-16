import Lean

/-!
Path test and oriented-face enumeration for the three-star insertion theorem.
No external certificate is loaded. The numerical predicates are reduced by
the kernel. An entry is a vertex label (a mask of four labels for real cells)
together with a bit set of incident faces. We split the exterior 05 arc, with zero,
one or two remaining arcs represented by degree-two vertices.
-/
namespace ThreeStarCensus
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Entry := Nat × Nat
abbrev Rows := List Entry
def bit (i : Nat) := 2^i
def linked (x y : Entry) : Bool := x.1 != y.1 && (x.2 &&& y.2) != 0

theorem rev {x y : Entry} (h : linked x y) : linked y x := by
  unfold linked at *
  rw [Nat.and_comm y.2, bne_comm]
  exact h

abbrev Rule := Entry → Entry → Bool

/-- Traversal through the remaining nodes in any order respecting r. -/
inductive Pass (r : Rule) (t : Entry) : Entry → Rows → Prop
  | done {s} : linked s t → r s t → Pass r t s []
  | next {s y L} : y ∈ L → s ∉ L → linked s y → r s y → Pass r t y (L.erase y) → Pass r t s L

theorem first {s t : Entry} {L : Rows} {r : Rule} (h : Pass r t s L) :
    ∃ y ∈ t :: L, linked s y := by
  cases h with
  | done a _ => exact ⟨t, .head _, a⟩
  | @next _ y _ b _ c _ _ => exact ⟨y, .tail _ b, c⟩

private theorem two {s t : Entry} {L : Rows} {r : Rule} (h : Pass r t s L)
    (st : s ≠ t) (ht : t ∉ L) :
    ∀ x ∈ L, ∃ y ∈ s :: t :: L, ∃ z ∈ s :: t :: L,
      y ≠ z ∧ linked x y ∧ linked x z := by
  induction h with
  | done _ _ => simp
  | @next s y L hy hs sy ok tail ih =>
    intro x hx
    by_cases e : x = y
    · subst x
      obtain ⟨z,hz,yz⟩ := first tail
      have k : z ∈ t :: L := by
        rcases List.mem_cons.mp hz with h | h
        · exact List.mem_cons.mpr (.inl h)
        · exact .tail _ (List.mem_of_mem_erase h)
      have neq : s ≠ z := by
        intro E
        subst z
        exact (List.mem_cons.mp k).elim st hs
      exact ⟨s,.head _,z,.tail _ k,neq,rev sy,yz⟩
    · have yt : y ≠ t := fun h => ht (h ▸ hy)
      have nt : t ∉ L.erase y := fun h => ht (List.mem_of_mem_erase h)
      obtain ⟨u,a,v,b,m⟩ := ih yt nt x ((List.mem_erase_of_ne e).mpr hx)
      have fr : ∀ w ∈ y :: t :: L.erase y, w ∈ s :: t :: L := by
        intro w hw
        simp only [List.mem_cons] at hw ⊢
        rcases hw with rfl | h | h
        · exact .inr (.inr hy)
        · exact .inr (.inl h)
        · exact .inr (.inr (List.mem_of_mem_erase h))
      exact ⟨u,fr u a,v,fr v b,m⟩

def degrees (s t : Entry) (L : Rows) : Bool :=
  L.all fun x => 2 ≤ ((s :: t :: L).filter (linked x)).length

theorem degrees_of_pass {s t : Entry} {L : Rows} {r : Rule} (h : Pass r t s L)
    (st : s ≠ t) (ht : t ∉ L) : degrees s t L := by
  refine List.all_eq_true.mpr ?_
  intro x hx
  obtain ⟨y,hy,z,hz,d,xy,xz⟩ := two h st ht x hx
  have p := List.mem_filter.mpr ⟨hy,xy⟩
  have q := List.mem_filter.mpr ⟨hz,xz⟩
  have pos := List.length_pos_of_mem p
  have bad : ((s :: t :: L).filter (linked x)).length ≠ 1 := by
    intro hl
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp hl
    rw [ha] at p q
    simp at p q
    exact d (p.trans q.symm)
  exact decide_eq_true (by omega)

/-- A neighbor left behind still needs two distinct neighbors in
the shorter path. Only neighbors of the node being removed need
this new test. -/
def leavesRoom (t y : Entry) (left candidates : Rows) :=
  candidates.all fun x =>
    x == y || 2 ≤ ((y :: t :: left).filter (linked x)).length

def seek (r : Rule) (t : Entry) : Nat → Entry → Rows → Bool
  | 0, s, _ => linked s t && r s t
  | k+1, s, L =>
    let candidates := L.filter (linked s)
    candidates.any fun y =>
      let left := L.erase y
      r s y && (leavesRoom t y left candidates && seek r t k y left)

theorem thorough {s t : Entry} {L : Rows} {r : Rule} (h : Pass r t s L)
    (st : s ≠ t) (ht : t ∉ L) : seek r t L.length s L := by
  induction h with
  | done a b => exact Bool.and_eq_true_iff.mpr ⟨a,b⟩
  | @next s y L hy hs sy ok tail ih =>
    have k : L.length = (L.erase y).length+1 := by
      have pos := List.length_pos_of_mem hy
      rw [List.length_erase_of_mem hy]
      omega
    rw [k, seek]
    have yt : y ≠ t := fun e => ht (e ▸ hy)
    have nt : t ∉ L.erase y := fun h => ht (List.mem_of_mem_erase h)
    refine List.any_eq_true.mpr ⟨y,List.mem_filter.mpr ⟨hy,sy⟩,?_⟩
    refine Bool.and_eq_true_iff.mpr ⟨ok,Bool.and_eq_true_iff.mpr ⟨?_,ih yt nt⟩⟩
    apply List.all_eq_true.mpr
    intro x hx
    rw [Bool.or_eq_true]
    by_cases eq : x = y
    · exact .inl (by simp [eq])
    · exact .inr (List.all_eq_true.mp (degrees_of_pass tail yt nt) x
        ((List.mem_erase_of_ne eq).mpr (List.mem_filter.mp hx).1))


/- Coordinates use rows p,a,b,c,A,X,B,Y,C,Z,t,l,r respectively. -/
abbrev Pt := Int × Int × Int × Int
def axes : List Pt := [(0,0,0,1),(1,0,0,0),(0,1,0,0),(0,0,1,0)]
def turn (q : Pt) : Pt := (q.2.2.1,q.1,q.2.1,q.2.2.2)
def symmetric (a : Pt) : List Pt :=
  let x : Pt := (50,-11,-30,10)
  axes ++ [a,x,turn a,turn x,turn (turn a),turn (turn x),
    (6,-6,1,3),(6,-4,-1,4),(1,-5,5,4)]
def flat := symmetric (25,-5,1,2)
def sharp := symmetric (50,-10,3,4)
def twoSite : List Pt :=
  axes ++ [(1,-1,-1,1),(440,-441,-503,502),(-313,327,328,502),
    (-327,0,1546,502),(486,-544,-55,502),(501,-553,-421,502)]
def reflex : List Pt :=
  axes ++ [(-1,1,-1,1),(-16,33,-17,13),(-19,81,-4,13),(-20,-3,32,13),
    (3,-8,74,13),(147,-9,-8,13),(-4,1,2,3),(-10,1,9,8),(2,1,-2,4)]
def det (a b c d : Pt) : Int :=
  let (i,j,k,l) := a
  let (m,n,o,p) := b
  let (q,r,s,t) := c
  let (u,v,w,x) := d
  (i*n-j*m)*(s*x-t*w) - (i*o-k*m)*(r*x-t*v) + (i*p-l*m)*(r*w-s*v) +
  (j*o-k*n)*(q*x-t*u) - (j*p-l*n)*(q*w-s*u) + (k*p-l*o)*(q*v-r*u)

abbrev Face := List Nat
def value (pts : List Pt) (z : Face) : Int :=
  det pts[z[0]!]! pts[z[1]!]! pts[z[2]!]! pts[z[3]!]!
def mask (z : Face) := (z.map bit).sum
def triples (n : Nat) :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter (i < ·)).flatMap fun j =>
      ((List.range n).filter (j < ·)).map fun k => [i,j,k]
def quads (n : Nat) :=
  (triples n).flatMap fun f =>
    ((List.range n).filter (f[2]! < ·)).map (fun x => f ++ [x])

def base : List Face :=
  [[1,2,3],[1,2,5],[1,4,5],[1,4,9],[2,3,7],[2,6,7],[2,5,6],
   [1,3,9],[3,8,9],[3,7,8]]
def slots (q : Face) (pos : Bool) :=
  ((List.range 4).map fun i =>
    bit (mask (q.erase q[i]!) + if (i%2 == 1) == pos then 1024 else 0)).sum
def opposite (m : Nat) := (m >>> 1024) + ((m % bit 1024) <<< 1024)
def remove (x y : Nat) := x ^^^ (x &&& y)
def exposed (m : Nat) := remove (opposite m) m
def wall (pts : List Pt) :=
  exposed (base.foldl (fun b f =>
    b ||| slots (0::f) (value pts (0::f) > 0)) 0)
/-- Only delete a candidate side uv when its projected direction
at one endpoint lies outside all incident sectors of the base. -/
def visibleAt (pts : List Pt) (u v : Nat) : Bool :=
  base.any fun f =>
    match f.erase u with
    | [x,y] =>
        let d := value pts [u,x,y,0]
        d * value pts [u,x,v,0] ≥ 0 && d * value pts [u,v,y,0] ≥ 0
    | _ => false

def forbidden (pts : List Pt) : List Nat :=
  (List.range 10).flatMap fun u =>
    ((List.range 10).filter (fun v => 0 < u && u < v &&
      !(visibleAt pts u v && visibleAt pts v u))).map (fun v => mask [u,v])

def pieces (pts : List Pt) : Rows :=
  let skip := forbidden pts
  (quads 10).filterMap fun q =>
    let d := value pts q
    let name := mask q
    if d == 0 || skip.any (fun e => name &&& e == e)
    then none else some (name, slots q (d > 0))

/- No extension can exist if an outstanding oriented face has no owner.
   Branch first on a face with a unique possible owner, when available. -/
def choose (m : Nat) (options : Rows) :=
  let (all,dup) := options.foldl
    (fun p t => (p.1 ||| t.2, p.2 ||| (p.1 &&& t.2))) (0,0)
  let once := remove m dup
  let todo := if (m &&& all) != m then 0 else if once != 0 then once else m
  todo ^^^ (todo &&& (todo-1))

def plain (t : Entry) : Entry := (t.1,(t.2 % bit 1024) ||| (t.2 >>> 1024))

/-- An empty sentinel row makes a depth overrun detectable. -/
def enumerate : Nat → Nat → Rows → Rows → List Rows
  | 0, _, _, _ => [[]]
  | k+1, used, avail, acc =>
    let m := exposed used
    if m == 0 then [acc] else
      let f := choose m avail
      if f == 0 then [] else
        avail.flatMap fun t =>
          if t.2 &&& f == 0 then [] else
            enumerate k (used ||| t.2) (avail.filter fun v => v.2 &&& t.2 == 0)
              (plain t :: acc)

def census (pts : List Pt) : List Rows :=
  let bd := wall pts
  enumerate 26 bd ((pieces pts).filter fun t => t.2 &&& bd == 0) []

def port (i : Nat) := bit (mask [0,i+4,4+(i+1)%6])
def start : Entry := (0,port 0)
def last : Entry := (1,port 5)

/-- Joins active in a test for one, two or three visits. -/
def extra (n : Nat) (l : Rows) : Rows :=
  let b := (2,port 1 ||| port 2)
  if n == 1 then l else if n == 2 then b :: l else b :: (3,port 3 ||| port 4) :: l

/-- In the two-visit test we require 01 and 25. In the three-visit
test we allow every internal pairing reconnecting the exterior. -/
def rule (n : Nat) : Rule := fun x y =>
  n != 2 || ((y.1 != 2 || (x.2 &&& port 1) != 0) &&
    (x.1 != 2 || (y.2 &&& port 2) != 0))

def excludes (n : Nat) (l : Rows) : Bool :=
  let nodes := extra n l
  !nodes.contains last && !seek (rule n) last nodes.length start nodes

theorem noPass {n : Nat} {l : Rows} (v : excludes n l) :
    ¬ Pass (rule n) last start (extra n l) := by
  intro yes
  simp [excludes] at v
  have y := thorough yes (by decide) v.1
  simp [y] at v

def test (typ : Nat) (l : Rows) : Bool :=
  !l.isEmpty &&
    (if typ == 1 then (l.length ≥ 14 || excludes 3 l) && (l.length ≥ 12 || excludes 1 l)
     else if typ == 2 then (l.length ≥ 13 || excludes 2 l)
     else excludes 3 l)

def verified (typ : Nat) (d : List Rows) := d.all (test typ)

theorem combine {typ : Nat} {A B : List Rows}
    (u : verified typ A) (v : verified typ B) : verified typ (A ++ B) := by
  simp [verified, List.all_append] at *
  exact ⟨u,v⟩

def points (typ : Nat) : List Pt :=
  if typ == 0 then flat else if typ == 1 then sharp else if typ == 2 then twoSite else reflex


open Lean Elab Command
/-- Evaluated data are only hints. The kernel rechecks the complete
list and every individual batch. Splitting the verification controls
the size of the kernel cache. -/
elab "cellBatch% " hints:str : term => do
  let readCell (word : String) : Entry :=
    let m := word.toNat?.getD 0
    let faces := (List.range 10).foldl (fun acc j =>
      if m &&& bit j == 0 then acc else acc ||| bit (m - bit j)) 0
    (m,faces)
  let rows := (hints.getString.splitOn "/").map (fun line =>
    (line.splitOn " ").map readCell)
  pure (toExpr rows)

elab "checkCensus " name:ident typ:num size:num stride:num : command => do
  let nameAt (s : String) (i : Nat) := mkIdent (name.getId.appendAfter (s ++ toString i))
  let mut tab ← `(([] : List Rows))
  let mut proof ← `((by decide : verified $typ []))
  let n := size.getNat
  if stride.getNat == 0 then throwError "zero stride"
  let len := stride.getNat
  let candidates := census (points typ.getNat)
  for j in [0:((n+len-1)/len)] do
    let offset := j*len
    let rows := (candidates.drop offset).take len
    let hints := Syntax.mkStrLit (String.intercalate "/" (rows.map fun cells =>
      String.intercalate " " (cells.map fun cell => toString cell.1)))
    let di := nameAt "Batch" j
    let hi := nameAt "Passages" j
    elabCommand (← `(private def $di : List Rows := cellBatch% $hints))
    elabCommand (← `(private theorem $hi : verified $typ $di := by decide +kernel))
    tab ← `(($tab ++ $di))
    proof ← `((combine $proof $hi))
    if (j+1)%10 == 0 || offset+len ≥ n then
      let line := s!"{name.getId}   {min n (offset+len)} of {n}   path tests"
      match ← IO.getEnv "TOPP29_CENSUS_PROGRESS" with
      | some path => IO.FS.withFile path .append (fun out => out.putStrLn line)
      | none => IO.eprintln line
  let eq := nameAt "Lists" n
  elabCommand (← `(private theorem $eq : census (points $typ) = $tab ∧
       (census (points $typ)).length = $size := by decide +kernel))
  match ← IO.getEnv "TOPP29_CENSUS_PROGRESS" with
  | some path => IO.FS.withFile path .append (fun out => out.putStrLn s!"{name.getId} lists checked")
  | none => pure ()
  elabCommand (← `(theorem $name : verified $typ (census (points $typ)) ∧
       (census (points $typ)).length = $size :=
       ⟨Eq.mpr (congrArg (fun d => verified $typ d = true) (And.left $eq)) $proof, And.right $eq⟩))


end ThreeStarCensus
