import Lean

namespace BlockBalance

/-- Four rail bits ordered x₀,x₁,y₀,y₁. -/
def bentRail (a : Nat) : Bool :=
  let u := a.testBit 0 ^^ a.testBit 2
  let v := a.testBit 1 ^^ a.testBit 3
  a.testBit 2 ^^ a.testBit 3 ^^ (u && v)

def characterBit (x mask : Nat) : Bool :=
  (List.range 4).foldl (fun b i => b ^^ (x.testBit i && mask.testBit i)) false

def numer (mask : Nat) : Int :=
  (List.range 16).foldl (fun acc x =>
    acc + (if bentRail x == characterBit x mask then 1 else -1)) 0

def transversal (mask : Nat) : Bool :=
  (mask.testBit 0 ^^ mask.testBit 2) && (mask.testBit 1 ^^ mask.testBit 3)

/-- Exactly the four transversals survive; each has magnitude 8/16. -/
theorem flatSupport : ((List.range 16).all (fun mask =>
  (numer mask).natAbs == (if transversal mask then 8 else 0))) = true := by decide

def fiberSum (mask x : Nat) : Int :=
  (List.range 16).foldl (fun acc y =>
    if (x &&& mask) == (y &&& mask) then
      acc + (if bentRail y then -1 else 1) else acc) 0

/-- Each retained pair has four completions with absolute sign sum two. -/
theorem fiberBias : ((List.range 16).all (fun mask =>
  !transversal mask || (List.range 16).all (fun x =>
    (fiberSum mask x).natAbs == 2))) = true := by decide

end BlockBalance

namespace BlockBalance

/-- Candidate cover counts shrink by a rational factor p/q per round. -/
theorem coverRounds (u : Nat → Nat) (p q : Nat)
    (step : ∀ j, q * u (j+1) ≤ p * u j) (t : Nat) :
    q^t * u t ≤ p^t * u 0 := by
  induction t with
  | zero => simp
  | succ j ih =>
    calc
      q^(j+1) * u (j+1) = q^j * (q * u (j+1)) := by
        simp [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ q^j * (p * u j) := Nat.mul_le_mul_left _ (step j)
      _ = p * (q^j * u j) := by rw [Nat.mul_left_comm]
      _ ≤ p * (p^j * u 0) := Nat.mul_le_mul_left _ ih
      _ = p^(j+1) * u 0 := by simp [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]

def certPair : Nat → Nat × Nat
  | 0 => (1,1)
  | k+1 => let (a,b) := certPair k; (3 * min a b, a+b)

theorem certRatio (k : Nat) :
    (certPair k).2 ≤ (certPair k).1 ∧ (certPair k).1 ≤ 2*(certPair k).2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    generalize h : certPair k = v at *
    rcases v with ⟨a,b⟩
    simp only [certPair, h, Nat.min_eq_right ih.1]
    constructor <;> omega

end BlockBalance
