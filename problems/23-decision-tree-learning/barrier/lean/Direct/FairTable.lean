import Direct.FairMass
import Mathlib.Data.Fin.VecNotation
/-!
Finite combinatorics of the four address bits. Each weight is the
conditional number of matching addresses scaled to total 16.
The kernel checks a table of 81 restrictions, independently of all
eight data bits. No compiled evaluation is needed.
-/

open UniformBarrier Finset
namespace Direct.UniformCost.Gate
abbrev A := Fin 4
abbrev D := Fin 8
abbrev Index := Sum A D

def mult (r : Pin) (v : Bool) : ℕ :=
  match r with
  | none => 1
  | some b => if b = v then 2 else 0

/-- Each line is one of the eight edges, in the order of the
matching in the paper, indexed starting at zero. -/
def count (a : Box A) (d : D) : ℕ :=
  let b := fun (i : A) => mult (a i)
  match d.val with
  | 0 => 2*b 1 false*b 2 false*b 3 false
  | 1 => 2*b 1 true *b 2 true *b 3 true
  | 2 => 2*b 0 false*b 1 true *b 3 false
  | 3 => 2*b 0 true *b 1 false*b 3 true
  | 4 => 2*b 0 false*b 1 false*b 2 true
  | 5 => 2*b 0 true *b 1 true *b 2 false
  | 6 => 2*b 0 false*b 2 false*b 3 true
  | _ => 2*b 0 true *b 2 true *b 3 false

def cap (a : Box A) (d : D) : ℕ := min 32 (9 * count a d)
def restCost (a : Box A) (d : D) : ℕ := 9 * count a d - cap a d

def tally (f : D → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

def fixedBits (a : Box A) : ℕ :=
  (a 0).isSome.toNat + (a 1).isSome.toNat +
    (a 2).isSome.toNat + (a 3).isSome.toNat

/-- Address credit in units of 1/32. At three reads the remaining
two addresses either point to one bit or to two different bits. -/
def fee (a : Box A) : ℕ :=
  match fixedBits a with
  | 0 => 0
  | 1 => 32
  | 2 => 64
  | 3 => if 80 < tally (restCost a) then 112 else 80
  | _ => 112

theorem total (f : D → ℕ) : (∑ d, f d) = tally f := by
  have h : (univ : Finset D) = {0,1,2,3,4,5,6,7} := by decide
  rw [h]
  simp [tally,show (0:D) ≠ 1 by decide]
  omega

theorem ext4 (a : Box A) :
    ![a 0, a 1, a 2, a 3] = a := by
  funext i
  have h : ∀ j : A, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases h i with h0|h1|h2|h3 <;> subst i <;> rfl

def good (a : Box A) : Prop :=
  tally (count a) = 16 ∧ tally (restCost a) ≤ fee a ∧
    ∀ i : A, a i = none →
      (fee (set a i false) + fee (set a i true) ≤ 2 * fee a + 64 ∧
       ∀ d : D, count (set a i false) d + count (set a i true) d = 2 * count a d)

instance (a : Box A) : Decidable (good a) := by unfold good; infer_instance

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

private theorem tab : ∀ w x y z : Pin, good ![w,x,y,z] := by decide +kernel

theorem checked (a : Box A) : good a := by
  rw [← ext4 a]
  exact tab _ _ _ _

theorem counts (a : Box A) : ∑ d, count a d = 16 := by
  rw [total]
  exact (checked a).1

theorem fee_ok (a : Box A) : ∑ d, restCost a d ≤ fee a := by
  rw [total]
  exact (checked a).2.1

theorem cap_ok (a : Box A) (d : D) : cap a d ≤ 32 := min_le_left _ _

theorem cap_sum (a : Box A) (d : D) :
    cap a d + restCost a d = 9 * count a d := by
  exact Nat.add_sub_of_le (min_le_right _ _)

theorem counts_step (a : Box A) (i : A) (h : a i = none) (d : D) :
    count (set a i false) d + count (set a i true) d = 2 * count a d :=
  ((checked a).2.2 i h).2 d

theorem fee_step (a : Box A) (i : A) (h : a i = none) :
    fee (set a i false) + fee (set a i true) ≤ 2 * fee a + 64 :=
  ((checked a).2.2 i h).1

theorem cap_step (a : Box A) (i : A) (h : a i = none) (d : D) :
    cap (set a i false) d + cap (set a i true) d ≤ 2 * cap a d := by
  have e := counts_step a i h d
  unfold cap
  omega

/-- Row-major binary addresses. The table uses one-based data
subscripts, so for example Lean chooses index 6 at address 0001. -/
def index (x : Input A) : D :=
  match x 0, x 1, x 2, x 3 with
  | false,false,false,false => 0
  | false,false,false,true  => 6
  | false,false,true,_      => 4
  | false,true,false,false  => 2
  | false,true,false,true   => 6
  | false,true,true,false   => 2
  | false,true,true,true    => 1
  | true,false,false,false  => 0
  | true,false,false,true   => 3
  | true,false,true,false   => 7
  | true,false,true,true    => 3
  | true,true,false,_       => 5
  | true,true,true,false    => 7
  | true,true,true,true     => 1

theorem lookup (x : Input A) (d : D) :
    count (full x) d = if d = index x then 16 else 0 := by
  have e : ![x 0,x 1,x 2,x 3] = x := by
    funext i
    have h : ∀ j : A, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases h i with h0|h1|h2|h3 <;> subst i <;> rfl
  have table : ∀ w x y z : Bool, ∀ j : D,
      count (full ![w,x,y,z]) j = if j = index ![w,x,y,z] then 16 else 0 := by
    decide +kernel
  rw [← e]
  exact table _ _ _ _ d

def gate (x : Input Index) : Bool :=
  x (.inr (index (fun i => x (.inl i))))

end Direct.UniformCost.Gate
