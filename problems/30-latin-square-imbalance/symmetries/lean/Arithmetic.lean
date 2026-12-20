import Init

/-!
The finite inequalities at order 88, with denominators cleared.
All enumeration uses reduction in the Lean kernel.
-/
namespace Balance.Order88

def mass (b : Int) := 3828 - b*(87-b)
def rmax (b : Int) := 1892+b
def orbit (b : Int) := 85 + mass b - 2610 + rmax b
def sq (t : Int) : Int := t*(t+1)*(2*t+1)/6
def lin (t : Int) : Int := t*(t+1)/2

-- Sum t^k with the last coefficient possibly fractional, scaled by
-- 85 for E and by 85^2 for the variance W.
def u1 (d : Int) :=
  let t := max 0 d / 85
  let r := max 0 d % 85
  85*lin t + r*(t+1)

def u2 (d : Int) :=
  let t := max 0 d / 85
  let r := max 0 d % 85
  85*sq t + r*(t+1)*(t+1)

def varSum (d : Int) :=
  let t := max 0 d / 85
  let r := max 0 d % 85
  85*85*(87*lin t-sq t) + r*r*(t+1)*(86-t)

def plus (b : Int) := 85*(87-b) - orbit b
def minus (b : Int) := 85*b - orbit b
def E (b : Int) := b*u2 (plus b) + (88-b)*u2 (minus b) - 87*u1 (minus b)
def W (b : Int) := varSum (plus b) + varSum (minus b)
def V (b : Int) :=
  87*87*88*b*(90-b) - 6*(b*b*sq (88-b) + (88-b)*(88-b)*sq (b-1))
def Z (b : Int) := 88*(88*88-1)/6 - mass b

-- 87 times the lower bound for 85Y+60X in the first test.
def lower (b : Int) :=
  87*31*30*(mass b-2610-87) + (31*30-105)*Z b -
    87*85*(30*lin (31-b) + (b*b*b-b)/3 + 3255)

def start (b : Int) : Int := if b ≤ 18 then 1200 else 0

def gap (b y : Int) := E b - 85*87*4047 + 87*(85-b)*y

def test (b : Int) : Bool :=
  (if b ≤ 18 then decide (9*(85*1305+2610-mass b+86*29+2*4047)^2 ≤
        85*85*16*105^3) else true) &&
  (if b ≤ 16 then decide (87*85*4047 < lower b)
   else (if b ≤ 18 then decide (87*(60*4047+25*1200) ≤ lower b) else true) &&
        decide (0 < gap b (start b)) &&
        decide (W b < 2*(85-b)*gap b (start b)) &&
        decide (W b * (V b + 6*87*88*start b) < 6*88*gap b (start b)^2))

set_option maxHeartbeats 3000000 in
theorem all_tests : (List.range 44).all (fun t => test t) = true := by decide +kernel

theorem at_rank (b : Int) (h : 0 ≤ b) (l : b ≤ 43) : test b = true := by
  have := List.all_eq_true.mp all_tests b.toNat (List.mem_range.mpr (by omega))
  simpa [Int.toNat_of_nonneg h] using this

#print axioms all_tests
#print axioms at_rank
end Balance.Order88
