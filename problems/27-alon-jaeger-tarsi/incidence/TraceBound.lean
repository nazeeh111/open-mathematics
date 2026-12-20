import TraceShell

/-!
A trace certificate applies to arbitrary finite lists of candidates over
the five-element field. Put the discrepancy Hy - uz in the syndrome argument.
The score is four times the rational character score when the multiplier is
constant on scalar orbits. No character sums over complex numbers are needed.
-/
namespace AJT.Incidence.Trace
open AJT.TraceShell

abbrev Word := List F

private theorem add (n : Nat) (f g : Word → Int) :
    cubeSum n (fun x => f x + g x) = cubeSum n f + cubeSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [cubeSum, ih]; ac_rfl

private theorem mul (n : Nat) (a : Int) (f : Word → Int) :
    cubeSum n (fun x => a * f x) = a * cubeSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [cubeSum, ih, Int.mul_add]

private theorem constant (n : Nat) (b : Int) :
    cubeSum n (fun _ => b) = (5:Int)^n * b := by
  induction n with
  | zero => simp [cubeSum]
  | succ n ih =>
    simp only [cubeSum, ih, Int.pow_succ, Int.mul_right_comm ((5:Int)^n) 5 b]
    omega

private theorem mono (n : Nat) (f g : Word → Int)
    (bound : ∀ x, x.length = n → f x ≤ g x) : cubeSum n f ≤ cubeSum n g := by
  induction n generalizing f g with
  | zero => exact bound [] rfl
  | succ n ih =>
    have step (a : F) := ih (fun x => f (a::x)) (fun x => g (a::x))
      (fun x hx => bound (a::x) (by simp [hx]))
    exact Int.add_le_add (step 0) (Int.add_le_add
      (Int.add_le_add (Int.add_le_add (step 1) (step 2)) (step 3)) (step 4))

private theorem first (n : Nat) (a b : Int) :
    cubeSum n (fun x => if weight x = 0 then a else b) = a + ((5:Int)^n-1)*b := by
  induction n with
  | zero => simp [cubeSum, weight]
  | succ n ih =>
    have nonzero : ∀ r : F, r ≠ 0 → ∀ x : Word, weight (r::x) ≠ 0 := by
      intro r hr x
      simp [weight,hr]
    have step (r : F) (h : r ≠ 0) :
        cubeSum n (fun x => if weight (r::x) = 0 then a else b) = (5:Int)^n*b := by
      simp only [if_neg (nonzero r h _),constant]
    have hz (x : Word) : weight ((0:F)::x) = weight x := by simp [weight]
    rw [cubeSum, step 1 (by decide), step 2 (by decide),
        step 3 (by decide), step 4 (by decide)]
    simp only [hz,ih,Int.sub_mul,Int.one_mul,Int.pow_succ,Int.mul_right_comm ((5:Int)^n) 5 b]
    omega

variable {α : Type} (L : List α) (s : α → Word)

def transform (coef : α → Int) (x : Word) : Int :=
  (L.map (fun y => coef y * trace (0 + dot (s y) x))).sum

def onKernel (coef : α → Int) : Int :=
  (L.map (fun y => if weight (s y) = 0 then coef y else 0)).sum

theorem traceIdentity (n : Nat) (coef : α → Int)
    (shape : ∀ y ∈ L, (s y).length = n) :
    cubeSum n (transform L s coef) = onKernel L s coef * ((5:Int)^n * 4) := by
  induction L with
  | nil =>
    change cubeSum n (fun _ => 0) = 0 * ((5:Int)^n * 4)
    rw [constant, Int.zero_mul, Int.mul_zero]
  | cons y ys ih =>
    have h : cubeSum n (fun x => trace (0 + dot (s y) x)) =
        if weight (s y) = 0 then (5:Int)^n * 4 else 0 := by
      rw [← shape y (by simp),orthogonality]
      rfl
    have a : onKernel (y::ys) s coef =
        (if weight (s y) = 0 then coef y else 0) + onKernel ys s coef := by
      simp [onKernel]
    have t : transform (y::ys) s coef = fun x =>
        coef y * trace (0 + dot (s y) x) + transform ys s coef x := by
      funext x
      simp [transform]
    rw [t,add,mul,h,ih (fun z hz => shape z (by simp [hz])),a,Int.add_mul]
    split <;> simp

private theorem nonneg (coef : α → Int)
    (pos : ∀ y ∈ L, weight (s y) = 0 → 0 ≤ coef y) :
    0 ≤ onKernel L s coef := by
  induction L with
  | nil => simp [onKernel]
  | cons y ys ih =>
    have h := ih (fun z hz => pos z (by simp [hz]))
    have h' := pos y (by simp)
    simp only [onKernel,List.map_cons,List.sum_cons] at *
    split <;> first | exact Int.add_nonneg (h' (by assumption)) h | omega

/-- A positive margin forces a selected candidate whose syndrome vanishes.
All hypotheses on the multipliers and the pointwise scores are explicit. -/
theorem positive (n : Nat) (coef : α → Int) (keep : α → Prop)
    (fee : Word → Int) (a b cost : Int) (shape : ∀ y ∈ L, (s y).length = n)
    (sign : ∀ y ∈ L, weight (s y) = 0 → ¬ keep y → coef y ≤ 0)
    (bound : ∀ x : Word, x.length = n →
        (if weight x = 0 then a else b) ≤ transform L s coef x + fee x)
    (spent : cubeSum n fee ≤ cost)
    (margin : cost < a + ((5:Int)^n-1)*b) :
    ∃ y ∈ L, weight (s y) = 0 ∧ keep y := by
  have h := mono n _ _ bound
  rw [first,add,traceIdentity L s n coef shape] at h
  apply Classical.byContradiction
  intro bad
  have neg : 0 ≤ onKernel L s (fun y => -coef y) := by
    apply nonneg
    intro y hy z
    have := sign y hy z (fun k => bad ⟨y,hy,z,k⟩)
    omega
  have opp : onKernel L s (fun y => -coef y) = -onKernel L s coef := by
    clear shape sign bound bad h neg
    induction L with
    | nil => simp [onKernel]
    | cons y ys ih =>
      simp only [onKernel,List.map_cons,List.sum_cons] at *
      split <;> omega
  rw [opp] at neg
  have p : (0:Int) ≤ 5^n * 4 := by
    have aux : ∀ k : Nat, (0:Int) ≤ 5^k := by
      intro k
      induction k with
      | zero => decide
      | succ k hk => rw [Int.pow_succ]; omega
    have hp := aux n
    omega
  have := Int.mul_nonneg neg p
  rw [Int.neg_mul] at this
  omega

#print axioms traceIdentity
#print axioms positive
end AJT.Incidence.Trace
