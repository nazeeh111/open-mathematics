import Std

/- The binary evaluation and coefficient step in singular specialization.
Exponents are recorded once per variable, in a fixed coordinate order.
The coefficient group can be the additive group of any field of characteristic two. -/

namespace Routing.Cube

class BinaryAdd (A : Type) extends Zero A, Add A where
  right : ∀ a : A, a + 0 = a
  left : ∀ a : A, 0 + a = a
  cancel : ∀ a : A, a + a = 0
  middle : ∀ p q r s : A, (p+q)+(r+s)=(p+r)+(q+s)

variable {A : Type} [BinaryAdd A]

def bitprod : List Nat → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | k :: ks, b :: bs => ((k == 0) || b) && bitprod ks bs

def squarefree : List Nat → Bool
  | [] => true
  | k :: ks => (k == 1) && squarefree ks

def supported : List Nat → Bool
  | [] => true
  | k :: ks => (k != 0) && supported ks

def weight (a : A) (b : Bool) : A := if b then a else 0

def cubeSum : Nat → (List Bool → A) → A
  | 0, f => f []
  | n+1, f => cubeSum n (fun v => f (false :: v)) +
              cubeSum n (fun v => f (true :: v))

theorem vanishing (n : Nat) (f : List Bool → A)
    (h : ∀ v, v.length = n → f v = 0) : cubeSum n f = 0 := by
  induction n generalizing f with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [cubeSum, ih _ (fun v hv => h _ (by simp [hv])),
      ih _ (fun v hv => h _ (by simp [hv])), BinaryAdd.left]

theorem distribute (n : Nat) (f g : List Bool → A) :
    cubeSum n (fun v => f v + g v) = cubeSum n f + cubeSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [cubeSum]
    rw [ih (fun v => f (false::v)) (fun v => g (false::v)),
        ih (fun v => f (true::v)) (fun v => g (true::v)), BinaryAdd.middle]

theorem evaluateOne (a : A) (xs : List Nat) :
    cubeSum xs.length (fun v => weight a (bitprod xs v)) =
      weight a (supported xs) := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    rw [List.length_cons,cubeSum]
    cases k with
    | zero =>
      simp only [bitprod,beq_self_eq_true,Bool.true_or,Bool.true_and]
      rw [BinaryAdd.cancel]
      rfl
    | succ t =>
      have h0 : cubeSum xs.length (fun v => weight a (bitprod ((t+1)::xs) (false::v))) = 0 :=
        vanishing _ _ (fun v _ => by simp [bitprod,weight])
      rw [h0, BinaryAdd.left]
      simpa [bitprod,supported] using ih

theorem degreeBound {xs : List Nat} (h : supported xs = true) : xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons k xs ih =>
    simp [supported] at h
    have := ih h.2
    simp only [List.length_cons,List.sum_cons]
    omega

theorem topOfMonomial (xs : List Nat) (d : xs.sum ≤ xs.length) :
    supported xs = squarefree xs := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    simp only [List.length_cons,List.sum_cons] at d
    cases k with
    | zero => rfl
    | succ t =>
      cases t with
      | zero =>
        simp only [supported,squarefree]
        rw [ih (by omega)]
        rfl
      | succ j =>
        have u : supported xs = false := by
          cases b : supported xs
          · rfl
          · have := degreeBound b
            omega
        simp [supported,squarefree,u]

abbrev Poly (A : Type) := List (A × List Nat)

def evalP : Poly A → List Bool → A
  | [], _ => 0
  | (a,xs) :: rest, v => weight a (bitprod xs v) + evalP rest v

def coeff : Poly A → A
  | [] => 0
  | (a,xs) :: rest => weight a (squarefree xs) + coeff rest

def bounded (n : Nat) (P : Poly A) :=
  ∀ p ∈ P, p.2.length = n ∧ p.2.sum ≤ n

theorem cubeCoefficient (n : Nat) (P : Poly A) (ok : bounded n P) :
    cubeSum n (evalP P) = coeff P := by
  induction P with
  | nil => exact vanishing _ _ (fun _ _ => rfl)
  | cons p P ih =>
    rcases p with ⟨a,xs⟩
    have q : xs.length = n ∧ xs.sum ≤ n := ok (a,xs) (by simp)
    have u := evaluateOne a xs
    rw [topOfMonomial xs (by omega),q.1] at u
    change cubeSum n (fun v => weight a (bitprod xs v) + evalP P v) = _
    rw [distribute,u,ih (fun p h => ok p (List.mem_cons_of_mem _ h))]
    rfl

theorem zeroCube {n : Nat} (P : Poly A) (ok : bounded n P)
    (h : ∀ v : List Bool, v.length=n → evalP P v = 0) : coeff P = 0 :=
  (cubeCoefficient _ _ ok).symm.trans (vanishing _ _ h)

/-- A regular denominator with a nonzero constant and triangular recurrence.
The operation prod can be the multiplication of the coefficient field. -/
theorem vanishQuotient (prod : A → A → A) (a : A)
    (injective : ∀ x, prod a x = 0 → x = 0) (q : Nat → A)
    (rest : Nat → (Nat → A) → A)
    (lower : ∀ n, (∀ j, j < n → q j = 0) → rest n q = 0)
    (eq : ∀ n, prod a (q n) + rest n q = 0) : ∀ n, q n = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply injective
    have t := eq n
    rw [lower n ih] at t
    rwa [BinaryAdd.right] at t

end Routing.Cube
