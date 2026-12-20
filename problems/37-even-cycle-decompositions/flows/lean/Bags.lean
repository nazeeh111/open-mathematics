import Petersen

namespace FourFlows.Cut

def val : Colour → Bool × Bool
  | .a => (true,false)
  | .b => (false,true)
  | .c => (true,true)

def add (x y : Bool × Bool) := (x.1 ^^ y.1, x.2 ^^ y.2)
def nil := (false,false)

theorem assoc (x y z : Bool × Bool) : add (add x y) z = add x (add y z) := by
  simp only [add,Bool.xor_assoc]

theorem cancel (x : Bool × Bool) : add x x = nil := by
  simp [add,nil]

theorem comm (x y : Bool × Bool) : add x y = add y x := by
  simp only [add,Bool.xor_comm]

def total : List Colour → Bool × Bool
  | [] => nil
  | col :: l => add (val col) (total l)

theorem join (l r : List Colour) : total (l ++ r) = add (total l) (total r) := by
  induction l with
  | nil => simp [total,add,nil]
  | cons x l ih => simp only [List.cons_append,total,ih,assoc]

theorem reorder {l r : List Colour} (h : l.Perm r) : total l = total r := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [total,ih]
  | swap x y l =>
    simp only [total, ← assoc]
    rw [comm (val y) (val x)]
  | trans _ _ ih jh => exact ih.trans jh

theorem vertices (l : List (List Colour)) (h : ∀ x ∈ l, total x = nil) :
    total l.flatten = nil := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatten_cons,join,h x (by simp),
        ih (by intro y hy; exact h y (by simp [hy])),cancel]

/-- Each row lists the incidences at one vertex. Internal edges give two
    copies of a colour. No ordering of the incidences is assumed. -/
def Realizes (outer : List Colour) : Prop :=
  ∃ (rows : List (List Colour)) (internal : List Colour),
    (∀ x ∈ rows, total x = nil) ∧
    rows.flatten.Perm (outer ++ (internal ++ internal))

theorem boundary {l : List Colour} (h : Realizes l) : total l = nil := by
  obtain ⟨rows,internal,conserves,perm⟩ := h
  have hz := vertices rows conserves
  rw [reorder perm, join,join,cancel] at hz
  have unit (x : Bool × Bool) : add x nil = x := by
    obtain ⟨u,v⟩ := x
    cases u <;> cases v <;> rfl
  rw [unit] at hz
  exact hz

theorem cubic {x y z : Colour} (h : Realizes [x,y,z]) : proper x y z = true := by
  have hz := boundary h
  cases x <;> cases y <;> cases z <;> first | rfl | contradiction

/-- A four-flow on bags whose interbag edges form the Petersen graph
    would induce ten conserved cubic boundary triples. -/
theorem noPetersen (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 z0 z1 z2 z3 z4 : Colour)
    (v0 : Realizes [x4,x0,y0]) (v1 : Realizes [x0,x1,y1])
    (v2 : Realizes [x1,x2,y2]) (v3 : Realizes [x2,x3,y3])
    (v4 : Realizes [x3,x4,y4]) (v5 : Realizes [z3,y0,z0])
    (v6 : Realizes [z4,y1,z1]) (v7 : Realizes [z0,y2,z2])
    (v8 : Realizes [z1,y3,z3]) (v9 : Realizes [z2,y4,z4]) : False := by
  apply petersen x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 z0 z1 z2 z3 z4
  simp only [valid,cubic v0,cubic v1,cubic v2,cubic v3,cubic v4,
    cubic v5,cubic v6,cubic v7,cubic v8,cubic v9,Bool.and_self]

end FourFlows.Cut
