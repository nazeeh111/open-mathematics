import Std

namespace AJT.TraceShell

abbrev F := Fin 5

def trace (t : F) : Int := if t = 0 then 4 else -1

theorem trace_step : ∀ t a : F,
    trace (t + 1*a) + trace (t + 2*a) + trace (t + 3*a) + trace (t + 4*a)
      = trace a * trace t := by decide

/-- All length-n words of weight k are visited once by fixing their first coordinate. -/
def shellSum : Nat → Nat → (List F → Int) → Int
  | 0, 0, f => f []
  | 0, _+1, _ => 0
  | n+1, 0, f => shellSum n 0 (fun x => f (0::x))
  | n+1, k+1, f => shellSum n (k+1) (fun x => f (0::x))
    + (shellSum n k (fun x => f (1::x)) + shellSum n k (fun x => f (2::x))
    + shellSum n k (fun x => f (3::x)) + shellSum n k (fun x => f (4::x)))

def dot : List F → List F → F
  | a::as, x::xs => x*a + dot as xs
  | _, _ => 0

/-- Multiply a polynomial by (1+cX), in coefficient form. -/
def factor (c : Int) (p : Nat → Int) : Nat → Int
  | 0 => p 0
  | k+1 => p (k+1) + c*p k

def constantOne : Nat → Int
  | 0 => 1
  | _+1 => 0

def raw : List F → Nat → Int
  | [] => constantOne
  | a::as => factor (trace a) (raw as)

private theorem plusAssoc : ∀ a b c : F, a+(b+c)=(a+b)+c := by decide
private theorem zeroTerm : ∀ t a : F, t + 0*a = t := by decide
private theorem zeroAdd : ∀ t : F, t + 0 = t := by decide

theorem shellTraceRaw (as : List F) (k : Nat) (t : F) :
    shellSum as.length k (fun x => trace (t + dot as x)) = raw as k * trace t := by
  induction as generalizing k t with
  | nil => cases k <;> simp [shellSum, dot, raw, constantOne, zeroAdd]
  | cons a as ih =>
    cases k with
    | zero => simpa [shellSum, dot, raw, factor, plusAssoc, zeroTerm] using ih 0 t
    | succ k =>
      simp only [List.length_cons, shellSum, dot, plusAssoc, zeroTerm, ih, raw, factor]
      rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add, trace_step, Int.add_mul,
          Int.mul_assoc (trace a)]
      simp only [Int.mul_left_comm]

private theorem factorsComm (c d : Int) (p : Nat → Int) (k : Nat) :
    factor c (factor d p) k = factor d (factor c p) k := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k <;> simp [factor, Int.mul_add, Int.mul_left_comm, Int.add_assoc,
      Int.add_comm, Int.add_left_comm]

/-- Coefficients of (1+4X)^z (1-X)^w. -/
def nonzeroFactors : Nat → Nat → Int
  | 0 => constantOne
  | w+1 => factor (-1) (nonzeroFactors w)

def kraw (z w : Nat) : Nat → Int :=
  match z with
  | 0 => nonzeroFactors w
  | z+1 => factor 4 (kraw z w)

private theorem addNonzero (z w k : Nat) :
    kraw z (w+1) k = factor (-1) (kraw z w) k := by
  induction z generalizing k with
  | zero => rfl
  | succ z ih =>
    change factor 4 (kraw z (w+1)) k = factor (-1) (factor 4 (kraw z w)) k
    rw [funext ih, factorsComm]

def zeros : List F → Nat
  | [] => 0
  | a::as => if a=0 then zeros as + 1 else zeros as

def weight : List F → Nat
  | [] => 0
  | a::as => if a=0 then weight as else weight as + 1

theorem raw_eq_kraw (as : List F) : raw as = kraw (zeros as) (weight as) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    by_cases h : a=0
    · simp [raw, zeros, weight, trace, h, ih, kraw]
    · funext k
      simp [raw, zeros, weight, trace, h, ih, addNonzero]

theorem shellTrace (as : List F) (k : Nat) (t : F) :
    shellSum as.length k (fun x => trace (t + dot as x)) =
      kraw (zeros as) (weight as) k * trace t := by
  rw [shellTraceRaw, raw_eq_kraw]

#print axioms shellTrace
/-- Sum over every word of the specified length. -/
def cubeSum : Nat → (List F → Int) → Int
  | 0, f => f []
  | n+1, f => cubeSum n (fun x => f (0::x)) +
    (cubeSum n (fun x => f (1::x)) + cubeSum n (fun x => f (2::x))
    + cubeSum n (fun x => f (3::x)) + cubeSum n (fun x => f (4::x)))

def cubeFactor : List F → Int
  | [] => 1
  | a::as => cubeFactor as * (1 + trace a)

private theorem cubeTraceFactor (as : List F) (t : F) :
    cubeSum as.length (fun x => trace (t + dot as x)) = cubeFactor as * trace t := by
  induction as generalizing t with
  | nil => simp [cubeSum, cubeFactor, dot, zeroAdd]
  | cons a as ih =>
    simp only [List.length_cons, cubeSum, dot, plusAssoc, zeroTerm, ih, cubeFactor]
    rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add, trace_step, ← Int.mul_add,
        Int.mul_assoc, Int.add_mul, Int.one_mul]

private theorem cubeFactorValue (as : List F) :
    cubeFactor as = if weight as = 0 then (5 : Int)^as.length else 0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    by_cases ha : a=0 <;> by_cases hw : weight as = 0 <;>
      simp [cubeFactor, weight, trace, ha, hw, ih, Int.pow_succ]

theorem orthogonality (as : List F) (t : F) :
    cubeSum as.length (fun x => trace (t + dot as x)) =
      if weight as = 0 then (5 : Int)^as.length * trace t else 0 := by
  rw [cubeTraceFactor, cubeFactorValue]
  split <;> simp

#print axioms orthogonality
end AJT.TraceShell
