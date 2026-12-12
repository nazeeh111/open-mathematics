import Std

/- Exact arithmetic for Example 4.3. No native evaluation. -/
namespace MarkedContacts

abbrev Point := Int × Int × Int

def points : List Point :=
  [(1,1,0), (-1,1,0), (-1,-1,0), (1,-1,0), (1,1,1), (-1,-1,1), (0,0,-2)]

def path : List (List Nat) :=
  [[0,1,3,6], [0,1,3,4], [1,3,4,5], [1,2,3,5], [1,2,3,6]]

def diff (x y : Point) : Point :=
  (x.1-y.1, x.2.1-y.2.1, x.2.2-y.2.2)

def volume (cell : List Nat) : Int :=
  let a := points[cell[0]!]!
  let (x,y,z) := diff points[cell[1]!]! a
  let (u,v,w) := diff points[cell[2]!]! a
  let (r,s,t) := diff points[cell[3]!]! a
  x*(v*t-w*s) - y*(u*t-w*r) + z*(u*s-v*r)

def adjacent (a b : List Nat) : Bool :=
  (a.filter (fun i => b.contains i)).length == 3

theorem contacts :
    path.Nodup ∧ path.all (fun c =>
      c.length == 4 && c.all (· < 7) && c.eraseDups.length == 4) = true ∧
    (path.zip (path.drop 1)).all (fun e => adjacent e.1 e.2) = true ∧
    [0,1,6].all (fun i => path[0]!.contains i) = true ∧
    [1,2,6].all (fun i => path[4]!.contains i) = true := by decide

theorem volumes :
    path.map (fun c => (volume c).natAbs) = [8,4,8,4,8] := by decide

/-- If the full degree is at most four, failure of strict surplus leaves
    degree four and at most two rim neighbors in each color. -/
theorem tight (inside red blue : Nat)
    (h : inside + red + blue ≤ 4)
    (bound : (2 - red) + (2 - blue) ≤ inside) :
    inside + red + blue = 4 ∧ red ≤ 2 ∧ blue ≤ 2 := by omega

#print axioms contacts
#print axioms volumes
#print axioms tight
end MarkedContacts
