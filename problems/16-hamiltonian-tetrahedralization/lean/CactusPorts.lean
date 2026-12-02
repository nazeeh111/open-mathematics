import Std

namespace CactusPorts

/-- The legs of a patch path have labels 0,1,2,3 in row-major order. -/
abbrev Pair := Nat × Nat
abbrev Code := List Pair

def states : List Code :=
  [[(0,1)], [(0,2)], [(0,3)], [(1,2)], [(1,3)], [(2,3)],
   [(0,1),(2,3)], [(0,2),(1,3)], [(0,3),(1,2)]]

inductive Kind | A | B | C deriving DecidableEq

def codes : Kind → List Nat
  | .A => [1,2,3,4,6]
  | .B => [0,1,4,5,6,7]
  | .C => [0,2,3,5,6,7]

def joinedKind : Kind → Kind → Kind
  | .A, .A | .B, .B => .B
  | .A, .B | .B, .A => .A
  | _, _ => .C

def stronger (k : Kind) : List Nat :=
  if k = .A then codes k ++ [7] else codes k

def transposedKind : Kind → Kind
  | .A => .C
  | .B => .B
  | .C => .A

def mark : Fin 5 → List Nat
  | 0 => [3,4]
  | 1 => [1,2]
  | 2 => [2,4]
  | 3 => [1,3]
  | 4 => [6]

def shift (n : Nat) (p : Pair) : Pair := (n+p.1, n+p.2)

def flatten (ids : List Nat) : Code :=
  (ids.zipIdx.flatMap fun (i,j) => (states[i]!).map (shift (4*j)))

def has (x : Nat) (a : Pair) : Bool := x == a.1 || x == a.2

def other (x : Nat) (a : Pair) : Nat := if x == a.1 then a.2 else a.1

/-- Join two path ends across one seam edge, counting any closed component. -/
def glue (state : Option (Nat × Code)) (e : Pair) : Option (Nat × Code) := do
  let (n, ps) ← state
  match ps.find? (has e.1), ps.find? (has e.2) with
  | none, none => some (n,ps)
  | some a, some b =>
    if a == b then some (n+1,ps.erase a)
    else some (n,(other e.1 a,other e.2 b) :: (ps.erase a).erase b)
  | _, _ => none

def equivalent (a b : Pair) : Bool := a == b || a == b.swap

def seriesOK (left right target : Nat) : Bool :=
  match [(1,4),(3,6)].foldl glue (some (0,flatten [left,right])) with
  | some (0,ps) =>
    let ports := [0,5,2,7]
    let goal := (states[target]!).map fun (a,b) => (ports[a]!,ports[b]!)
    ps.length == goal.length && goal.all fun e => ps.any (equivalent e)
  | _ => false

def ringOK (a b c : Nat) : Bool :=
  [(1,4),(3,6),(5,8),(7,10),(9,0),(11,2)].foldl glue
    (some (0,flatten [a,b,c])) == some (1,[])

def swapOK (i j : Nat) : Bool :=
  let perm := [0,2,1,3]
  let ps := (states[i]!).map fun (a,b) => (perm[a]!,perm[b]!)
  let goal := states[j]!
  ps.length == goal.length && goal.all fun e => ps.any (equivalent e)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- One certified pair of child choices per guaranteed series output. -/
def seriesWitness : Kind → Kind → List Pair
  | .A, .A => [(2,3), (6,1), (4,6), (3,2), (6,6), (1,4)]
  | .A, .B => [(6,1), (2,5), (3,0), (4,6), (6,6), (1,4)]
  | .A, .C => [(2,3), (2,5), (3,0), (3,2), (6,6), (6,7)]
  | .B, .A => [(6,1), (0,2), (5,3), (4,6), (6,6), (1,4)]
  | .B, .B => [(0,0), (6,1), (4,6), (5,5), (6,6), (1,4)]
  | .B, .C => [(0,0), (0,2), (5,3), (5,5), (6,6), (6,7)]
  | .C, .A => [(2,3), (0,2), (5,3), (3,2), (6,6), (7,6)]
  | .C, .B => [(0,0), (2,5), (3,0), (5,5), (6,6), (6,7)]
  | .C, .C => [(0,0), (0,2), (3,0), (3,2), (6,6), (6,7)]

def ringWitness : Kind → Kind → Kind → Nat × Nat × Nat
  | .A, .A, .A => (1,4,6)
  | .A, .A, .B => (1,4,6)
  | .A, .A, .C => (1,4,6)
  | .A, .B, .A => (1,4,6)
  | .A, .B, .B => (1,4,6)
  | .A, .B, .C => (1,4,6)
  | .A, .C, .A => (2,5,3)
  | .A, .C, .B => (2,3,0)
  | .A, .C, .C => (2,3,0)
  | .B, .A, .A => (0,2,3)
  | .B, .A, .B => (1,4,6)
  | .B, .A, .C => (0,2,3)
  | .B, .B, .A => (1,4,6)
  | .B, .B, .B => (0,0,0)
  | .B, .B, .C => (0,0,0)
  | .B, .C, .A => (0,2,3)
  | .B, .C, .B => (0,0,0)
  | .B, .C, .C => (0,0,0)
  | .C, .A, .A => (0,2,3)
  | .C, .A, .B => (2,3,0)
  | .C, .A, .C => (0,2,3)
  | .C, .B, .A => (2,5,3)
  | .C, .B, .B => (0,0,0)
  | .C, .B, .C => (0,0,0)
  | .C, .C, .A => (0,2,3)
  | .C, .C, .B => (0,0,0)
  | .C, .C, .C => (0,0,0)

def markedWitness : Fin 5 → Kind → Kind → Nat × Nat × Nat
  | 0, .A, .A => (4,6,1)
  | 0, .A, .B => (3,2,5)
  | 0, .A, .C => (3,2,5)
  | 0, .B, .A => (3,0,2)
  | 0, .B, .B => (4,6,1)
  | 0, .B, .C => (3,0,2)
  | 0, .C, .A => (3,0,2)
  | 0, .C, .B => (3,2,5)
  | 0, .C, .C => (3,0,2)
  | 1, .A, .A => (1,4,6)
  | 1, .A, .B => (1,4,6)
  | 1, .A, .C => (1,4,6)
  | 1, .B, .A => (1,4,6)
  | 1, .B, .B => (1,4,6)
  | 1, .B, .C => (1,4,6)
  | 1, .C, .A => (2,5,3)
  | 1, .C, .B => (2,3,0)
  | 1, .C, .C => (2,3,0)
  | 2, .A, .A => (4,6,1)
  | 2, .A, .B => (2,3,0)
  | 2, .A, .C => (2,3,0)
  | 2, .B, .A => (2,5,3)
  | 2, .B, .B => (4,6,1)
  | 2, .B, .C => (2,5,3)
  | 2, .C, .A => (2,5,3)
  | 2, .C, .B => (2,3,0)
  | 2, .C, .C => (2,3,0)
  | 3, .A, .A => (1,4,6)
  | 3, .A, .B => (1,4,6)
  | 3, .A, .C => (1,4,6)
  | 3, .B, .A => (1,4,6)
  | 3, .B, .B => (1,4,6)
  | 3, .B, .C => (1,4,6)
  | 3, .C, .A => (3,0,2)
  | 3, .C, .B => (3,2,5)
  | 3, .C, .C => (3,0,2)
  | 4, .A, .A => (6,1,4)
  | 4, .A, .B => (6,1,4)
  | 4, .A, .C => (6,6,7)
  | 4, .B, .A => (6,1,4)
  | 4, .B, .B => (6,1,4)
  | 4, .B, .C => (6,6,7)
  | 4, .C, .A => (6,7,6)
  | 4, .C, .B => (6,6,7)
  | 4, .C, .C => (6,6,7)

/-- Compute the exact endpoint gluing on every certificate row. -/
theorem series_table (a b : Kind) :
    let out := stronger (joinedKind a b)
    let w := seriesWitness a b
    w.length = out.length ∧
      (out.zip w).all (fun (i,x,y) =>
        (codes a).contains x && (codes b).contains y && seriesOK x y i) = true := by
  cases a <;> cases b <;> decide

theorem transpose_table (a : Kind) :
    (codes (transposedKind a)).all (fun target =>
      (stronger a).any (fun source => swapOK source target)) = true := by
  cases a <;> decide

def validRing (a b c : List Nat) (w : Nat × Nat × Nat) : Bool :=
  a.contains w.1 && b.contains w.2.1 && c.contains w.2.2 && ringOK w.1 w.2.1 w.2.2

theorem unmarked_table (a b c : Kind) :
    validRing (codes a) (codes b) (codes c) (ringWitness a b c) = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem marked_table (m : Fin 5) (a b : Kind) :
    validRing (mark m) (codes a) (codes b) (markedWitness m a b) = true := by
  match m with
  | 0 | 1 | 2 | 3 | 4 => cases a <;> cases b <;> decide

theorem series_choices {a b : Kind} {target : Nat} (h : target ∈ stronger (joinedKind a b)) :
    ∃ x ∈ codes a, ∃ y ∈ codes b, seriesOK x y target = true := by
  obtain ⟨lengths,good⟩ := series_table a b
  have mapped := List.map_fst_zip (l₁ := stronger (joinedKind a b))
    (l₂ := seriesWitness a b) (by omega)
  rw [← mapped] at h
  obtain ⟨⟨_,x,y⟩,mem,rfl⟩ := List.mem_map.mp h
  have row := List.all_eq_true.mp good _ mem
  simp at row
  exact ⟨x,row.1.1,y,row.1.2,row.2⟩

/-- Series expressions are open chains. Rotating two joined pieces makes a
branch; every child chain of length at least two can be formed in this way. -/
inductive Expr
  | empty
  | series (a b : Expr)
  | rotatedJoin (a b : Expr)

def kind : Expr → Kind
  | .empty => .A
  | .series a b => joinedKind (kind a) (kind b)
  | .rotatedJoin a b => transposedKind (joinedKind (kind a) (kind b))

def supports : Expr → Nat → Prop
  | .empty, i => i ∈ codes .A
  | .series a b, i =>
    ∃ x y, supports a x ∧ supports b y ∧ seriesOK x y i = true
  | .rotatedJoin a b, i =>
    ∃ x y j, supports a x ∧ supports b y ∧ seriesOK x y j = true ∧ swapOK j i = true

private theorem weak_in_strong (k : Kind) : ∀ i ∈ codes k, i ∈ stronger k := by
  cases k <;> simp [stronger]
  exact fun _ h => Or.inl h

theorem grammar_closure (e : Expr) : ∀ i ∈ codes (kind e), supports e i := by
  induction e with
  | empty => exact fun _ h => h
  | series a b ha hb =>
    intro i h
    obtain ⟨x,hx,y,hy,ok⟩ := series_choices (weak_in_strong _ i h)
    exact ⟨x,y,ha x hx,hb y hy,ok⟩
  | rotatedJoin a b ha hb =>
    intro i h
    have avail := List.all_eq_true.mp (transpose_table (joinedKind (kind a) (kind b))) i h
    obtain ⟨j,mj,turn⟩ := List.any_eq_true.mp avail
    obtain ⟨x,hx,y,hy,ok⟩ := series_choices mj
    exact ⟨x,y,j,ha x hx,hb y hy,ok,turn⟩

/-- Close an arbitrary cyclic word, after compressing it into three open pieces. -/
theorem ring_exists (a b c : Expr) :
    ∃ x y z, supports a x ∧ supports b y ∧ supports c z ∧ ringOK x y z = true := by
  generalize hw : ringWitness (kind a) (kind b) (kind c) = w
  obtain ⟨x,y,z⟩ := w
  have ok := unmarked_table (kind a) (kind b) (kind c)
  rw [hw] at ok
  simp [validRing] at ok
  exact ⟨x,y,z,grammar_closure a x ok.1.1.1,grammar_closure b y ok.1.1.2,
    grammar_closure c z ok.1.2,ok.2⟩

/-- At a marked empty sector, enforce one of the five distinct restrictions. -/
theorem marked_ring_exists (m : Fin 5) (b c : Expr) :
    ∃ x y z, x ∈ mark m ∧ supports b y ∧ supports c z ∧ ringOK x y z = true := by
  generalize hw : markedWitness m (kind b) (kind c) = w
  obtain ⟨x,y,z⟩ := w
  have ok := marked_table m (kind b) (kind c)
  rw [hw] at ok
  simp [validRing] at ok
  exact ⟨x,y,z,ok.1.1.1,grammar_closure b y ok.1.1.2,
    grammar_closure c z ok.1.2,ok.2⟩

/-- All port patterns of a strip after appending one elementary column.
Only the nine pairings in `states` are possible output codes. -/
def appendColumn (left : List Nat) : List Nat :=
  (List.range states.length).filter fun target =>
    left.any fun x => (codes .A).any fun y => seriesOK x y target

/-- Exact unmarked signatures indexed by the number of columns after the first. -/
def stripSignature : Nat → List Nat
  | 0 => codes .A
  | n + 1 => appendColumn (stripSignature n)

theorem strip_two : appendColumn (codes .A) = codes .B := by decide
theorem strip_three : appendColumn (codes .B) = stronger .A := by decide
theorem strip_four : appendColumn (stronger .A) = codes .B := by decide

/-- Every positive even length and every odd length at least three have
exactly the two- and three-column signatures, respectively. -/
theorem strip_parity (k : Nat) :
    stripSignature (2*k+1) = codes .B ∧
    stripSignature (2*k+2) = stronger .A := by
  induction k with
  | zero =>
    constructor
    · exact strip_two
    · exact (congrArg appendColumn strip_two).trans strip_three
  | succ k ih =>
    have evenStep : stripSignature (2*(k+1)+1) = codes .B := by
      rw [show 2*(k+1)+1 = (2*k+2)+1 by omega, stripSignature, ih.2, strip_four]
    constructor
    · exact evenStep
    · rw [show 2*(k+1)+2 = (2*(k+1)+1)+1 by omega, stripSignature, evenStep, strip_three]

#print axioms strip_parity

#print axioms series_table
#print axioms transpose_table
#print axioms unmarked_table
#print axioms marked_table
#print axioms grammar_closure
#print axioms ring_exists
#print axioms marked_ring_exists

end CactusPorts
