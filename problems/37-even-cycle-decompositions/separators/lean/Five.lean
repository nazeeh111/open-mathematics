import Transfer

/-!
Explicit proof objects at the exceptional complete graph. Vertices 0,1,2
are X,Y,Z. Vertices 3,4 are P,Q. Paths list their endpoints. A cycle
lists its start once and the closing edge is added by the checker.
All assignments and all claimed offers are checked in the kernel.
-/
namespace Triples.Five
abbrev Route := List Nat
abbrev E := Nat × Nat
def edge (x y : Nat) : E := (min x y,max x y)
def walk : Route → List E
  | x :: y :: xs => edge x y :: walk (y :: xs)
  | _ => []

def loop (p : Route) : List E :=
  if p.isEmpty then [] else walk (p ++ [p.headD 5])

def target : List E := [(0,3),(0,4),(1,3),(1,4),(2,3),(2,4),(3,4)]

def correct (p q r : List E) : Bool :=
  let all := p ++ q ++ r
  decide (all.length = 7) && target.all (fun e => all.contains e)

def val (x : Face) (e : E) : Bool :=
  if e == (3,4) then bit x 0 else if e == (0,3) then bit x 1
  else if e == (0,4) then bit x 2 else true

def wt (x : Face) (p : List E) : Bool := p.foldl (fun a b => a ^^ val x b) false

def goodPath (p : Route) (u v : Nat) : Bool :=
  decide p.Nodup && ((p.headD 5 == u && p.getLast?.getD 5 == v) ||
    (p.headD 5 == v && p.getLast?.getD 5 == u))

def okT (x y : Face) (a b c : Route) : Bool :=
  goodPath a 1 2 && goodPath b 0 2 && goodPath c 0 1 &&
  !a.contains 0 && !b.contains 1 && !c.contains 2 &&
  correct (walk a) (walk b) (walk c) &&
  (wt x (walk a) == bit y 0) && (wt x (walk b) == bit y 1) &&
  (wt x (walk c) == bit y 2)

def okB (x : Face) (i : Corner) (d : Bool) (p q cap : Route) : Bool :=
  let u := (i.val+1)%3
  let v := (i.val+2)%3
  goodPath p u v && goodPath q u v && !p.contains i.val &&
  (cap.isEmpty || (decide (cap.length ≥ 3) && decide cap.Nodup &&
    cap.contains i.val && !cap.contains u && !cap.contains v)) &&
  correct (walk p) (walk q) (loop cap) &&
  (wt x (walk p) == d) && (wt x (walk q) == !d) && !wt x (loop cap)

def routeT (x y : Face) : Route × Route × Route :=
  if y.val ≥ 2 then ([1,3,4,2],[0,3,2],[0,4,1]) else
  if (bit x 2 ^^ true) == bit y 2 then
    ([1,3,2],[0,3,4,2],[0,4,1])
  else ([1,3,2],[0,4,2],[0,3,4,1])

def routeB (x : Face) (i : Corner) (d : Bool) : Route × Route × Route :=
  if i.val == 0 then ([1,3,4,2],[1,4,0,3,2],[]) else
  let u := if i.val == 1 then 2 else 1
  if bit x 0 then ([0,3,4,u],[0,4,i.val,3,u],[]) else
  if (bit x 1 ^^ true) == d then ([0,3,u],[0,4,u],[i.val,3,4])
  else ([0,4,u],[0,3,u],[i.val,3,4])

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem turns : ∀ x y : Face, three x y = true →
    okT x y (routeT x y).1 (routeT x y).2.1 (routeT x y).2.2 = true := by
  decide +kernel

theorem pairs : ∀ x : Face, ∀ i : Corner, ∀ d : Bool, two x i d = true →
    okB x i d (routeB x i d).1 (routeB x i d).2.1 (routeB x i d).2.2 = true := by
  decide +kernel

/-- Even correct path weights do not compensate for an edge used twice. -/
theorem repeatedEdgeRejected : okT 2 3 [1,3,4,2] [0,4,2] [0,3,1] = false := by decide

theorem negativeControl : okB 0 1 true [0,3,2] [0,4,2] [] = false := by decide

end Triples.Five
