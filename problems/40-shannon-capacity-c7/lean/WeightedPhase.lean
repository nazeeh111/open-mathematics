import Phases

/-!
Counting an instruction table when the common phase has an arbitrary
finite ticket law. For the two phases in Section 13 the conditional
tables are those of Phases. The test may leave any addresses unused.
-/
namespace C7.WeightedPhase
open Phases
variable {B A : Type}

def mix (q : Law B) (w : B → Law A) : Law (B × A) :=
  q.flatMap fun v => extend v (w v.1) Prod.mk

theorem expectation (q : Law B) (w : B → Law A) (f : B × A → Nat) :
    sum (mix q w) f = sum q (fun b => sum (w b) (fun x => f (b,x))) := by
  induction q with
  | nil => rfl
  | cons v q ih =>
    rw [mix, List.flatMap_cons, add, extend_sum]
    exact congrArg (v.2 * sum (w v.1) (fun x => f (v.1,x)) + ·) ih

theorem total (q : Law B) (w : B → Law A) {n : Nat}
    (h : ∀ b, mass (w b) = n) : mass (mix q w) = mass q * n := by
  change sum _ (fun _ => 1) = _
  rw [expectation]
  change sum q (fun b => mass (w b)) = _
  simp only [h]
  induction q with
  | nil => simp [mass,sum]
  | cons v q ih =>
    change v.2*n + sum q (fun _ => n) = (v.2*1+mass q)*n
    rw [ih, Nat.mul_one, Nat.add_mul]

variable [DecidableEq B]

def tickets (q : Law B) (b : B) := sum q (fun c => if b = c then 1 else 0)

def probe (b : B) (f : A → Nat) (s : B × A) :=
  if b = s.1 then f s.2 else 0

theorem unique {b c : B} {f g : A → Nat} {s : B × A}
    (x : probe b f s ≠ 0) (y : probe c g s ≠ 0) : b = c := by
  unfold probe at x y
  split at x <;> split at y <;> simp_all

theorem weight (q : Law B) (w : B → Law A) (b : B) (f : A → Nat) :
    sum (mix q w) (probe b f) = tickets q b * sum (w b) f := by
  rw [expectation]
  have sel (c : B) : sum (w c) (fun x => probe b f (c,x)) =
      sum (w b) f * (if b = c then 1 else 0) := by
    by_cases e : b = c
    · subst c
      simp [probe]
    · have z (l : Law A) : sum l (fun _ => 0) = 0 := by
        induction l <;> simp_all [sum]
      simp [probe,e,z]
  simp only [sel]
  rw [scale, Nat.mul_comm]
  rfl

theorem conditional (q : Law Bool) (l : List Axis) (b : Bool) :
    sum (mix q (fun c => arrays c l)) (probe b (test l)) =
      tickets q b * (l.map fun a => sum (a.menu b) (indicator a.probe)).prod := by
  rw [weight, independent]

theorem denominator (q : Law Bool) {l : List Axis} {D : Nat}
    (h : ∀ a ∈ l, ∀ b, mass (a.menu b) = D) :
    mass (mix q (fun c => arrays c l)) = mass q * D^l.length :=
  total _ _ (size h)

theorem blank (q : Law Bool) (b : Bool) :
    sum (mix q (fun c => arrays c [])) (probe b (test [])) = tickets q b := by
  rw [conditional]
  simp

theorem rounded (k D right other : Nat) :
    D*((k*right/D)*other) ≤ k*right*other := by
  rw [← Nat.mul_assoc, Nat.mul_comm D]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

def actual : Law Bool := [(false,510355184922410),(true,489644815077590)]

theorem concrete :
    mass actual = 10^15 ∧ tickets actual false = 510355184922410 ∧
      tickets actual true = 489644815077590 := by decide +kernel

-- The two probes in Section 13. For the right menu the second entry
-- collects the complement of the first instruction, not a new instruction.
def left : Bool → Law Nat
  | false => [(15,10^15)]
  | true => [(32,10^15)]

def right : Bool → Law Nat
  | false => [(0,198761632050188),(1,801238367949812)]
  | true => [(1,10^15)]

def event (s t : Option Nat) : Nat :=
  let l : List Axis := [⟨left,s⟩,⟨right,t⟩]
  sum (mix actual (fun b => arrays b l)) (fun x => test l x.2)

theorem incompatible :
    event (some 32) (some 0) = 0 ∧
    event (some 32) none = 489644815077590*10^30 ∧
    event none (some 0) = 510355184922410*198761632050188*10^15 ∧
    event none none = 10^45 := by decide +kernel

#print axioms C7.WeightedPhase.total
#print axioms C7.WeightedPhase.unique
#print axioms C7.WeightedPhase.weight
#print axioms C7.WeightedPhase.conditional
#print axioms C7.WeightedPhase.denominator
#print axioms C7.WeightedPhase.blank
#print axioms C7.WeightedPhase.rounded
#print axioms C7.WeightedPhase.concrete
#print axioms C7.WeightedPhase.incompatible
end C7.WeightedPhase
