import WeakRotation

/-!
Two strict integer examples for the lower bound on signed rotations.
The geometric interpretation and the cyclic relabelings are separate.
-/

namespace PairedCycles.Weak.Examples

structure Point where
  x : Int
  y : Int
  z : Int

private def lower : Point := ⟨0,0,-100⟩
private def upper : Point := ⟨0,0,100⟩

/-- Signed determinant with the first point as origin. -/
def det (a b c d : Point) : Int :=
  (b.x-a.x) * ((c.y-a.y)*(d.z-a.z) - (c.z-a.z)*(d.y-a.y))
  - (b.y-a.y) * ((c.x-a.x)*(d.z-a.z) - (c.z-a.z)*(d.x-a.x))
  + (b.z-a.z) * ((c.x-a.x)*(d.y-a.y) - (c.y-a.y)*(d.x-a.x))

/-- Two height lists over the same projected heptagon. -/
def rim (second : Bool) : Nat → Point
  | 0 => ⟨0,5,0⟩
  | 1 => ⟨-3,4,0⟩
  | 2 => ⟨-5,1,0⟩
  | 3 => ⟨-2,-4,1⟩
  | 4 => ⟨2,-4,if second then -1 else 1⟩
  | 5 => ⟨5,-2,-1⟩
  | _ => ⟨4,3,if second then -3 else -2⟩

def word (q : Nat → Point) : Word := fun i j k l =>
  let v := det (q i) (q j) (q k) (q l)
  if v < 0 then .neg else if v = 0 then .zero else .pos

/-- Test the signs at both poles and on every rim quadruple, including
the strict wraparound inequality for the two-pole determinants. -/
def strict (q : Nat → Point) : Bool :=
  (List.range 7).all fun l =>
    det lower upper (q l) (q ((l+1)%7)) > 0 &&
    (List.range l).all fun k =>
      det lower upper (q k) (q l) != 0 &&
      (List.range k).all fun j =>
        det lower (q j) (q k) (q l) > 0 &&
        det upper (q j) (q k) (q l) < 0 &&
        (List.range j).all fun i => word q i j k l != .zero

private instance (w : Word) (i : Nat) (b : Bool) : Decidable (S w i b) := by
  unfold S
  infer_instance

private instance (w : Word) (i : Nat) (b : Bool) : Decidable (T w i b) := by
  unfold T
  infer_instance

def signedStarts : List (Nat × Bool) :=
  (List.range 7).flatMap fun i => [(i,false),(i,true)]

def hitsS (w : Word) := signedStarts.filter fun p => decide (S w p.1 p.2)
def hitsT (w : Word) := signedStarts.filter fun p => decide (T w p.1 p.2)

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

/-- The first example admits a unique signed rotation in the two lists. -/
theorem first : strict (rim false) = true ∧
    hitsS (word (rim false)) = [(6,false)] ∧ hitsT (word (rim false)) = [] := by
  decide +kernel

/-- The second admits just two adjacent T rotations of opposite signs. -/
theorem second : strict (rim true) = true ∧
    hitsS (word (rim true)) = [] ∧ hitsT (word (rim true)) = [(5,true),(6,false)] := by
  decide +kernel

end PairedCycles.Weak.Examples
