import Std

/-!
Seven rectangular matchings and a failed width test.

The two lists each have 45 marked rows. Signs are fixed across all seven
choices of a lattice. Two more rows contain a total of ten cap marks.
Only the two lattices of full height have to pass the cap test. These are
arithmetic tests on marks. The negative width excludes a disk in this model.
-/

namespace Nets.RowExample
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

abbrev Row := Fin 45

def index (i : Row) : Int := i.val - (22 : Int)

def near (m i : Int) : Int := (i + m / 2) / m

def f (i : Int) : Int :=
  45 * (5 * near 15 i - 4 * near 5 i - near 3 (i - 5 * near 5 i))

def g (i : Int) : Int := 45 * (5 * near 9 i - near 3 i) - 31*i

structure Mark where
  x : Int
  y : Int
  plus : Bool

def signed (l : List Int) (i : Int) : Bool :=
  if i < 0 then !(l.contains (-i)) else l.contains i

def left (i : Row) : Mark :=
  let r := index i
  ⟨2 * f r, 2*r, signed [1,3,5,6,8,11,13,15,16,18,20,21] r⟩

def right (i : Row) : Mark :=
  let r := index i
  ⟨225 + 2 * g r, 2*r, signed [2,3,5,8,11,12,14,17,20,21] r⟩

def cap (i : Fin 10) : Mark :=
  let s : Int := if i.val < 6 then 1 else -1
  ⟨s*(1080+45*i.val), -45*s, [0,3,5,8].contains i.val⟩

structure Chart where
  h : Int
  e : Int
  z : Int
  a : Int
  b : Int

def chart (i : Fin 7) : Chart :=
  match i.val with
  | 0 => ⟨45, 0, 0, 45, 225⟩
  | 1 => ⟨45, 180, 0, 225, 45⟩
  | 2 => ⟨15, 135, 225, 675, 15⟩
  | 3 => ⟨9, 711, 0, 1125, 9⟩
  | 4 => ⟨5, 1170, 225, 2025, 5⟩
  | 5 => ⟨3, 987, 0, 375, 27⟩
  | _ => ⟨3, 2862, 2250, 3375, 3⟩

def d (l : Chart) : Int := 10125 / l.h

/-- The two basis columns map under the same integral matrix to multiples
of the two target periods. The matrix determinant and the area are checked. -/
def rectangular (l : Chart) : Prop :=
  0 < l.h ∧ l.h ≤ 45 ∧ 0 ≤ l.e ∧ l.e < d l ∧
  0 < l.a ∧ 0 < l.b ∧ d l * l.h = 10125 ∧ l.a*l.b = 10125 ∧
  l.a ∣ (59 * d l) ∧ l.b ∣ (41 * d l) ∧
  l.a ∣ (59*l.e - 36*l.h) ∧ l.b ∣ (41*l.e - 25*l.h)

instance (l : Chart) : Decidable (rectangular l) := by unfold rectangular; infer_instance

theorem lattices :
    (59 : Int)*(-25) - (-36)*41 = 1 ∧
    (∀ i, rectangular (chart i)) ∧
    ∀ i j, (chart i).a = (chart j).a → i = j := by decide +kernel

def same (l : Chart) (x y : Int) : Bool :=
  y % (2*l.h) == 0 &&
  (x - (y / (2*l.h))*(2*l.e)) % (2*d l) == 0

def equalAt (l : Chart) (p q : Mark) : Bool := same l (p.x-q.x) (p.y-q.y)

def oppositeAt (l : Chart) (p q : Mark) : Bool :=
  same l (p.x+q.x-2*l.z) (p.y+q.y)

def InjectiveAt {n} (l : Chart) (p : Fin n → Mark) : Prop :=
  ∀ i j, equalAt l (p i) (p j) = true → i = j

instance {n} (l : Chart) (p : Fin n → Mark) : Decidable (InjectiveAt l p) :=
  by unfold InjectiveAt; infer_instance

/-- Reverse the consecutive blocks cut at a and b. -/
def reverseBlocks (a b : Nat) (i : Row) : Row :=
  let j := if i.val < a then a - 1 - i.val
           else if i.val < b then a + b - 1 - i.val else b + 44 - i.val
  ⟨j % 45, Nat.mod_lt _ (by decide)⟩

def leftMate (l : Chart) : Row → Row :=
  if l.z = 0 then reverseBlocks 45 45
  else if l.h = 5 then reverseBlocks 5 15 else reverseBlocks 15 45

def rightMate (l : Chart) : Row → Row :=
  if l.h = 3 ∧ l.e = 987 then reverseBlocks 36 39
  else if l.h = 9 ∨ l.e = 2862 then reverseBlocks 36 45 else reverseBlocks 45 45

def PairedAt (l : Chart) (p : Row → Mark) (mate : Row → Row) : Prop :=
  ∀ i, let j := mate i
       mate j = i ∧ oppositeAt l (p i) (p j) = true ∧
       (if i = j then (p i).plus = false else (p i).plus ≠ (p j).plus)

instance (l : Chart) (p : Row → Mark) (m : Row → Row) : Decidable (PairedAt l p m) :=
  by unfold PairedAt; infer_instance

def capMate (l : Chart) (i : Fin 10) : Fin 10 :=
  ⟨((if l.e = 0 then 12 else 14) - i.val) % 10, Nat.mod_lt _ (by decide)⟩

def CapPairs (l : Chart) : Prop :=
  ∀ i, let j := capMate l i
       capMate l j = i ∧
       (if i = j then oppositeAt l (cap i) (cap i) = true ∧ (cap i).plus = false
        else (oppositeAt l (cap i) (cap j) || equalAt l (cap i) (cap j)) = true ∧
             (cap i).plus ≠ (cap j).plus)

instance (l : Chart) : Decidable (CapPairs l) := by unfold CapPairs; infer_instance

theorem caps : ∀ i, (chart i).h = 45 → CapPairs (chart i) := by decide +kernel

theorem profile : ∀ j : Row,
    let i := index j
    f (-i) = -f i ∧ g (-i) = -g i ∧ 45 ∣ f i ∧ 45 ∣ (g i + 31*i) ∧
    (i < 22 → -90 ≤ f (i+1)-f i ∧ f (i+1)-f i ≤ 135 ∧
                -76 ≤ g (i+1)-g i ∧ g (i+1)-g i ≤ 149) := by decide +kernel

theorem left_unique : ∀ i, InjectiveAt (chart i) left := by decide +kernel
theorem right_unique : ∀ i, InjectiveAt (chart i) right := by decide +kernel
theorem left_pairs : ∀ i, PairedAt (chart i) left (leftMate (chart i)) := by decide +kernel
theorem right_pairs : ∀ i, PairedAt (chart i) right (rightMate (chart i)) := by decide +kernel

def gap (i : Int) : Int := 225 + 2 * g i - 2 * f i

theorem failure : gap (-7) = -61 ∧
    gap (-15) - gap (-10) - gap (-12) + gap (-7) = -900 := by decide +kernel

/-- A linear correction and two arbitrary periodic corrections. -/
def changed (u v : Int → Int) (a b i : Int) : Int :=
  gap i + a*i + b + u i + v i

theorem obstruction (u v : Int → Int) (a b : Int)
    (hu : ∀ i, u (i+5) = u i) (hv : ∀ i, v (i+3) = v i) :
    ¬ ∀ i : Int, -22 ≤ i → i ≤ 22 →
      0 < changed u v a b i ∧ changed u v a b i < 450 := by
  intro h
  have x := (h (-15) (by decide) (by decide)).1
  have y := (h (-10) (by decide) (by decide)).2
  have z := (h (-12) (by decide) (by decide)).2
  have w := (h (-7) (by decide) (by decide)).1
  unfold changed at x y z w
  have u1 : u (-10) = u (-15) := by
    simpa only [show (-15 : Int) + 5 = -10 by decide] using hu (-15)
  have u2 : u (-7) = u (-12) := by
    simpa only [show (-12 : Int) + 5 = -7 by decide] using hu (-12)
  have v1 : v (-12) = v (-15) := by
    simpa only [show (-15 : Int) + 3 = -12 by decide] using hv (-15)
  have v2 : v (-7) = v (-10) := by
    simpa only [show (-10 : Int) + 3 = -7 by decide] using hv (-10)
  rw [u1] at y
  rw [v1] at z
  rw [u2,v2] at w
  have δ := failure.2
  omega

#print axioms lattices
#print axioms caps
#print axioms profile
#print axioms left_unique
#print axioms right_unique
#print axioms left_pairs
#print axioms right_pairs
#print axioms failure
#print axioms obstruction
end Nets.RowExample
