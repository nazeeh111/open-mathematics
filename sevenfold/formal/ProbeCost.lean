import Uniform

/-! The corner count. The geometric and integral estimates are in the
    written proof. The independent formal grid bound uses Constants.lean. -/
namespace Nets.Probe

/-- Circular walks, also covering plans with both endpoints fixed. -/
def Q : Nat → Nat
  | 1 => 1
  | 2 => 2
  | 3 => 72
  | 4 => 10560
  | 5 => 1319424
  | 6 => 393848832
  | 7 => 89736167424
  | 8 => 64985168510976
  | _ => 0

/-- Plans sharing an endpoint and satisfying the exterior matches. -/
def H : Nat → Nat
  | 1 => 1
  | 2 => 48
  | 3 => 30088
  | 4 => 27388752
  | _ => 0

/-- The remainder after a deletion may have a flat root with two slots. -/
def E (s : Nat) := Q s + 2 * H s

def qNext (s : Nat) :=
  8 * (13 * Q (s-1) + 4 * (s-3) *
    before (fun i => H (i+2) * Q (s-(i+2))) (s/2-1))

def hNext (s : Nat) :=
  Q s + 2 * H (s-1) + 22 * (8 * E (s-1) + 4 * (s-2) *
    before (fun i => H (i+2) * E (s-(i+2))) (s-2))

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem checked :
    Q 1 = 1 ∧ H 1 = 1 ∧ Q 2 = 2 ∧
    H 2 = Q 2 + 2 * H 1 + 8*2*2 + 6*2 ∧ Q 3 = 3*6*2*Q 2 ∧
    (∀ i : Fin 5, Q (i.val+4) = qNext (i.val+4)) ∧
    (∀ i : Fin 2, H (i.val+3) = hNext (i.val+3)) := by
  decide +kernel

theorem total : Q 8 = 64985168510976 ∧ Q 8 < 10^14 := by
  decide +kernel

/-- The successive leaf bins reach 2 h ((3/2)^k - 1).
    These are their endpoints in units of h, with denominator 2^k. -/
def scaledEnd : Nat → Nat
  | 0 => 0
  | k+1 => 3 * scaledEnd k + 2^(k+1)

theorem reaches (k : Nat) : scaledEnd k + 2 * 2^k = 2 * 3^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scaledEnd, Nat.pow_succ, Nat.pow_succ]
    omega

/-- Clear the denominators in the skipped proportions. -/
def circleLoss (s : Nat) : Prop :=
  let d := 2 * 3^13
  let b := 4 * (s-3) + 2
  4 * (s * 2^13 * b + (s-3) * d) ≤ d * b

instance (s : Nat) : Decidable (circleLoss s) := by
  unfold circleLoss
  infer_instance

theorem skips :
    20 * 2^8 < 3^8 ∧ 21 * 10^6 < 5 * 13^6 ∧
    9 * 2^6 < 3^6 ∧ (∀ i : Fin 5, circleLoss (i.val+4)) ∧
    (let d := 2 * 3^8 - 2^8
     1000 * (4 * 2^8 * 9 + 2 * d) < 302 * d * 9) := by
  decide +kernel

def fact : Nat → Nat
  | 0 => 1
  | j+1 => (j+1) * fact j

/-- Two positive terms for 2 atanh(1/3), eight terms for exp(13/4)
    multiplied by 7! 4^7, then 2 (1+13/4) < 22 (0.69-0.302). -/
theorem weight :
    69 * 81 < 100 * 2 * (27+1) ∧
    24 * fact 7 * 4^7 <
      before (fun j => 13^j * 4^(7-j) * (fact 7 / fact j)) 8 ∧
    8500 < 22 * (690-302) := by
  decide +kernel

#print axioms checked
#print axioms reaches
#print axioms skips
#print axioms weight
#print axioms total
end Nets.Probe
