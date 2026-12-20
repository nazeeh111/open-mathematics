import Init

/-!
Finite ticket counts for the common bit in Theorem 11.7.
Each axis is one distinct address. The probe at an unused address
is absent. Sampling an array includes every address, used or not.
-/
namespace C7.Phases
set_option maxHeartbeats 1500000
variable {A B C : Type}

abbrev Law (A : Type) := List (A × Nat)

def sum (a : Law A) (f : A → Nat) := (a.map (fun z => z.2 * f z.1)).sum
def mass (a : Law A) := sum a (fun _ => 1)

def extend (x : A × Nat) (ys : Law B) (g : A → B → C) : Law C :=
  ys.map fun y => (g x.1 y.1, x.2*y.2)

def join (xs : Law A) (ys : Law B) (g : A → B → C) : Law C :=
  xs.flatMap fun x => extend x ys g

theorem extend_sum (x : A × Nat) (ys : Law B) (g : A → B → C) (f : C → Nat) :
    sum (extend x ys g) f = x.2 * sum ys (fun y => f (g x.1 y)) := by
  induction ys with
  | nil => simp [extend,sum]
  | cons y ys ih =>
    change x.2*y.2*f (g x.1 y.1) + sum (extend x ys g) f =
      x.2*(y.2*f (g x.1 y.1) + sum ys (fun z => f (g x.1 z)))
    rw [ih, Nat.mul_add, Nat.mul_assoc]

theorem add (xs ys : Law A) (f : A → Nat) :
    sum (xs ++ ys) f = sum xs f + sum ys f := by simp [sum]

theorem join_sum (xs : Law A) (ys : Law B) (g : A → B → C) (f : C → Nat) :
    sum (join xs ys g) f = sum xs (fun x => sum ys (fun y => f (g x y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [join, List.flatMap_cons, add, extend_sum]
    exact congrArg (x.2 * sum ys (fun y => f (g x.1 y)) + ·) ih

theorem scale (xs : Law A) (f : A → Nat) (k : Nat) :
    sum xs (fun x => k * f x) = k * sum xs f := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    change x.2*(k*f x.1) + sum xs (fun y => k*f y) = k*(x.2*f x.1 + sum xs f)
    rw [ih, Nat.mul_add, Nat.mul_left_comm x.2 k]

theorem prod (xs : Law A) (ys : Law B) (g : A → B → C)
    (f : C → Nat) (a : A → Nat) (b : B → Nat)
    (h : ∀ x y, f (g x y) = a x * b y) :
    sum (join xs ys g) f = sum xs a * sum ys b := by
  rw [join_sum]
  simp only [h,scale]
  have e := scale xs a (sum ys b)
  rw [Nat.mul_comm (sum ys b)] at e
  simpa only [Nat.mul_comm (sum ys b)] using e

structure Axis where
  menu : Bool → Law Nat
  probe : Option Nat

def indicator : Option Nat → Nat → Nat
  | none, _ => 1
  | some j, t => if j = t then 1 else 0

def arrays (b : Bool) : List Axis → Law (List Nat)
  | [] => [([],1)]
  | a::l => join (a.menu b) (arrays b l) List.cons

def test : List Axis → List Nat → Nat
  | [], [] => 1
  | a::l, i::w => indicator a.probe i * test l w
  | _, _ => 0

theorem independent (b : Bool) (l : List Axis) :
    sum (arrays b l) (test l) =
      (l.map fun a => sum (a.menu b) (indicator a.probe)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [arrays, List.map_cons, List.prod_cons, ← ih]
    exact prod _ _ _ _ _ _ (fun _ _ => rfl)

def tag (b : Bool) (l : List Axis) : Law (Bool × List Nat) :=
  (arrays b l).map (fun w => ((b,w.1),w.2))

def schedule (l : List Axis) := tag false l ++ tag true l

def bit (b : Bool) (l : List Axis) (s : Bool × List Nat) :=
  if b = s.1 then test l s.2 else 0

theorem fixed {s : Bool × List Nat} {b c : Bool} {l k : List Axis}
    (x : bit b l s ≠ 0) (y : bit c k s ≠ 0) : b = c := by
  unfold bit at x y
  split at x <;> split at y <;> simp_all

theorem keyed (b c : Bool) (l : List Axis) :
    sum (tag c l) (bit b l) = if b = c then sum (arrays c l) (test l) else 0 := by
  unfold tag
  generalize arrays c l = w
  by_cases h : b = c
  · simp [sum,bit,h,Function.comp_def]
  · induction w <;> simp_all [sum,bit]

theorem phase (b : Bool) (l : List Axis) :
    sum (schedule l) (bit b l) =
      (l.map fun a => sum (a.menu b) (indicator a.probe)).prod := by
  rw [schedule, add, keyed, keyed]
  cases b <;> simp [independent]

theorem size {l : List Axis} {D : Nat}
    (h : ∀ a ∈ l, ∀ b, mass (a.menu b) = D) (b : Bool) :
    mass (arrays b l) = D^l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e := h a (List.mem_cons_self ..) b
    have u := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have k : mass (arrays b (a::l)) = mass (a.menu b) * mass (arrays b l) :=
      prod (a.menu b) (arrays b l) List.cons (fun _ => 1) (fun _ => 1)
        (fun _ => 1) (fun _ _ => rfl)
    rw [k,e,u,List.length_cons,Nat.pow_succ,Nat.mul_comm D]

theorem fair {l : List Axis} {D : Nat}
    (h : ∀ a ∈ l, ∀ b, mass (a.menu b) = D) :
    mass (schedule l) = 2 * D^l.length := by
  have m (b : Bool) : mass (tag b l) = D^l.length := by
    simpa [mass,tag,sum,Function.comp_def] using size h b
  have k : mass (schedule l) = mass (tag false l) + mass (tag true l) := add _ _ _
  rw [k,m,m,Nat.two_mul]

theorem down (right other : Nat) :
    2*((right/2)*other) ≤ right*other := by
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem empty (b : Bool) : sum (schedule []) (bit b []) = 1 ∧ mass (schedule []) = 2 := by
  cases b <;> decide

#print axioms C7.Phases.phase
#print axioms C7.Phases.fixed
#print axioms C7.Phases.fair
#print axioms C7.Phases.down
#print axioms C7.Phases.empty
end C7.Phases
