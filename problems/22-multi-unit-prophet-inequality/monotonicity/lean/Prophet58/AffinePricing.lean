import Prophet58.AffineTable
import Mathlib.Data.Nat.Factorial.Basic

/-! Natural-number tests at the endpoints of a capacity interval.
A zero upper endpoint denotes a ray. Division in the real proof
is replaced by positive factors here. -/
namespace Prophet58.Affine.Grid

def rise (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => (k+i+1)*rise k i

def den (k m : ℕ) := m.factorial * P^(k+1) * P^m

def filled (k : ℕ) (q : ℕ) : ℕ → ℕ
  | 0 => q^(k+1)
  | m+1 => P*(m+1)*filled k q m + rise k (m+1)*q^(k+1)*(P-q)^(m+1)

def price (j M q c : ℕ) : Bool :=
  if j=0 then decide (q=P) else
    let B := den (j-1) M
    decide (q ≤ P) && decide (M*S*B ≤ c*B+M*S*filled (j-1) q M)

def linear (k M : ℕ) := 15015*k*M*(k+M)
def deduction (k M : ℕ) := 1500*M*M+10000*k*M+10300*k*k
def block (k M : ℕ) := 100000*k*M*(k+M)
def shift (k M : ℕ) := 11750*k*M*M

def margin (k M c : ℕ) : Bool :=
  decide (deduction k M ≤ linear k M) &&
  decide ((block k M*c-shift k M*S)^2*(k+M) ≤
    ((linear k M-deduction k M)*S)^2*k*M)

end Prophet58.Affine.Grid
