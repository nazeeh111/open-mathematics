import Lean

namespace ThreeRejectionHardLaw

def steps : Nat := 512
def valueScale : Nat := 10^12
def rateScale : Nat := 1000

structure Values where
  one : Nat
  two : Nat
  three : Nat
  deriving DecidableEq

def zero : Values := ⟨0, 0, 0⟩

/-- Rewards and intensities, both scaled by 1000. -/
def atoms : List (Nat × Nat) :=
  [(321, 2503), (475, 1938), (582, 1015), (1000, 1696)]

def ceiling (numerator divisor : Nat) : Nat := (numerator + divisor - 1) / divisor

def increase (threshold : Nat) : Nat :=
  let numerator := (atoms.map fun (reward, rate) =>
    rate * (reward * (valueScale / rateScale) - threshold)).sum
  ceiling numerator (steps * rateScale)

def force (n : Nat) (continuation : Nat → Values) : Values :=
  match n with
  | 0 => continuation 0
  | k + 1 => continuation (k + 1)

def step (v : Values) : Values :=
  force (v.one + increase v.one) fun one =>
  force (v.two + increase (v.two - v.one)) fun two =>
  force (v.three + increase (v.three - v.two)) fun three =>
  ⟨one, two, three⟩

/-- Power of two iteration, using logarithmic recursion on the exponent. -/
def iteratePower (f : Values → Values) : Nat → Values → Values
  | 0 => f
  | i + 1 => fun x =>
    let g := iteratePower f i
    g (g x)


def run (f : Values → Values) : Nat → Values → Values
  | 0, x => x
  | n + 1, x => run f n (f x)

theorem run_add (f : Values → Values) (a b : Nat) (x : Values) :
    run f (a+b) x = run f b (run f a x) := by
  induction a generalizing x with
  | zero => simp [run]
  | succ n ih => simp [Nat.succ_add, run, ih]

theorem iteratePower_eq_run (f : Values → Values) (i : Nat) (x : Values) :
    iteratePower f i x = run f (2^i) x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => simp [iteratePower, ih, Nat.pow_succ, Nat.mul_two, run_add]

def block : Values → Values := iteratePower step 6

def checkpoints : List Values :=
  [⟨332934440872, 459057983799, 493038123962⟩,
   ⟨491004721485, 774572009634, 918675041041⟩,
   ⟨592619081374, 980920704086, 1238706180152⟩,
   ⟨670559169795, 1133523527419, 1472578244187⟩,
   ⟨733587766043, 1253142524712, 1657072792553⟩,
   ⟨784557735735, 1354362542535, 1808348397849⟩,
   ⟨825776134448, 1441004968150, 1934777127455⟩,
   ⟨859108632052, 1517983618134, 2047286536027⟩]

def confirms (f : Values → Values) : Values → List Values → Bool
  | _, [] => true
  | x, y :: rest => decide (f x = y) && confirms f y rest

theorem confirms_sound (f : Values → Values) (x : Values) (ys : List Values)
    (h : confirms f x ys = true) :
    run f ys.length x = ys.getLastD x := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [confirms, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.length_cons, run, h.1, ih y h.2]
    cases ys <;> rfl

theorem run_blocks (f g : Values → Values) (size : Nat)
    (h : ∀ x, g x = run f size x) (n : Nat) (x : Values) :
    run g n x = run f (size * n) x := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih =>
    calc
      run g (n + 1) x = run g n (g x) := rfl
      _ = run f (size * n) (g x) := ih _
      _ = run f (size * n) (run f size x) := congrArg _ (h x)
      _ = run f (size + size * n) x := (run_add f _ _ _).symm
      _ = run f (size * (n + 1)) x := by rw [Nat.mul_succ, Nat.add_comm]

theorem atom_intensity_admissible :
    (atoms.map Prod.snd).sum ≤ rateScale * steps := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checkpoints_verified : confirms block zero checkpoints = true := by decide

theorem online_endpoint :
    (run step steps zero).three = 2047286536027 := by
  have h := confirms_sound block zero checkpoints checkpoints_verified
  have hb := run_blocks step block (2^6) (iteratePower_eq_run step 6)
    checkpoints.length zero
  exact congrArg Values.three (hb.symm.trans h)

def factorial : Nat → Nat
  | 0 => 1
  | i + 1 => (i + 1) * factorial i

def degree : Nat := 40

def taylorDenominator : Nat := factorial degree * rateScale ^ degree

def taylorNumerator (rate : Nat) : Nat :=
  ((List.range (degree + 1)).map fun i =>
    rate ^ i * (factorial degree / factorial i) * rateScale ^ (degree - i)).sum

/-- Rounded-up integer bound on the shortage below three at this layer. -/
def shortageUpper (rate : Nat) : Nat :=
  let deficit := 6 * rateScale^2 + 4 * rate * rateScale + rate^2
  ceiling (valueScale * deficit * taylorDenominator)
    (2 * rateScale^2 * taylorNumerator rate)

/-- Each layer has its reward width and the cumulative intensity above it. -/
def layersFrom : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], _, _ => []
  | (reward, rate) :: rest, previous, above =>
    (reward - previous, above) :: layersFrom rest reward (above - rate)

def prophetLower : Nat :=
  let layers := layersFrom atoms 0 (atoms.map Prod.snd).sum
  ((layers.map fun (width, rate) => width * (3 * valueScale - shortageUpper rate)).sum
    / rateScale)

def meanNumerator : Nat := (atoms.map fun (reward, rate) => reward * rate).sum

def refinementAtCutoff : Nat :=
  ceiling (3 * meanNumerator * valueScale) (10000 * rateScale^2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem prophet_floor : prophetLower ≥ 2268802536693 := by decide

theorem refinement_exact : refinementAtCutoff = 1203222900 := by decide

/-- The fixed-point bounds suffice for an additive gap above 0.22. -/
theorem hard_gap_arithmetic :
    (run step steps zero).three + refinementAtCutoff + 220000000000 < prophetLower := by
  rw [online_endpoint, refinement_exact]
  exact Nat.lt_of_lt_of_le (by decide) prophet_floor

#print axioms online_endpoint
#print axioms prophet_floor
#print axioms refinement_exact
#print axioms hard_gap_arithmetic

end ThreeRejectionHardLaw
