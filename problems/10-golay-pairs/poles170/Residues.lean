import Std

/-! The final two ternary factors in the 170 calculation. The two lists are
their weight-17 factor supports in coordinates 2j-13 modulo 17. -/
namespace PoleResidues
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def left (k t : Nat) :=
  (t + 4)^k + (t + 6)^k + (t + 10)^k + (t + 16)^k +
  (t + 1)^k + (t + 7)^k + (t + 11)^k + (t + 13)^k

def right (k t : Nat) :=
  (t + 4)^k + (t + 6)^k + (t + 12)^k + (t + 14)^k + (t + 16)^k +
  (t + 3)^k + (t + 5)^k + (t + 11)^k + (t + 13)^k

def shifted (f : Nat → Nat) (t e a : Nat) :=
  f (t + e + a) + f (t + e + 16*a) + f (t + 16*e + a) +
  f (t + 16*e + 16*a) + f (t + e)

def moment (k x y e a : Nat) :=
  (shifted (left k) x e a + shifted (right k) y (16*e) a) % 17

/-- Expanded second moment after reducing coefficients modulo 17. -/
def second (x y e : Nat) :=
  (6*x*x + 11*y*y + 7*y + 15 + (2 + 16*x + 16*y)*e) % 17

def blocked (x y e a : Nat) : Bool :=
  moment 4 x y e a != 0 || moment 6 x y e a != 0 || moment 8 x y e a != 0

def each (f : Nat → Bool) := (List.range 17).all f

theorem exhaustive :
    (each fun x => each fun y => each fun e =>
       second x y e != 0 || each (blocked x y e)) = true := by
  decide +kernel

theorem specialize {f : Nat → Bool} (h : each f = true)
    {x : Nat} (hx : x < 17) : f x = true :=
  List.all_eq_true.mp h x (List.mem_range.mpr hx)

theorem obstruction (x y e a : Nat) (hx : x < 17) (hy : y < 17)
    (he : e < 17) (ha : a < 17) (h₂ : second x y e = 0)
    (h₄ : moment 4 x y e a = 0) (h₆ : moment 6 x y e a = 0)
    (h₈ : moment 8 x y e a = 0) : False := by
  have good := specialize (specialize (specialize exhaustive hx) hy) he
  simp only [h₂, bne_self_eq_false, Bool.false_or] at good
  have impossible := specialize good ha
  simp [blocked, h₄, h₆, h₈] at impossible

#print axioms exhaustive
#print axioms obstruction
end PoleResidues
