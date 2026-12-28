import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Integer certificates for the character estimates at five

These are arithmetic checks on the displayed coefficients, separate from
the written argument linking projective relations to witness counts. All
evaluations use Lean reduction. No external numerical solver is used.
-/

namespace AJT.Certificates

/-- Multiplicative recurrence to evaluate binomial coefficients in the kernel. -/
def binom (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => binom n j * (n-j) / (j+1)

theorem binom_eq (n j : ℕ) : binom n j = n.choose j := by
  induction j with
  | zero => simp [binom]
  | succ j ih =>
    rw [binom, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]

def kraw (m l z : ℕ) : ℤ :=
  ((List.range (l+1)).map fun i =>
    (binom z i : ℤ) * 4^i * binom (m-z) (l-i) * (-1)^(l-i)).sum

/-- All entries have the common positive denominator `den`.
`a[j]` multiplies the j-th binomial moment. Each pair (l,c) means
subtract c times the l-th Krawtchouk polynomial. -/
structure Row where
  n : ℕ
  m : ℕ
  den : ℕ
  a : List ℤ
  corrections : List (ℕ × ℕ)
  lower : ℕ

def Row.rank (r : Row) := r.m - r.n

def Row.slack (r : Row) (z : ℕ) : ℤ :=
  (r.a.zipIdx.map fun t => t.1 * (binom z t.2 : ℤ)).sum -
    (r.corrections.map fun t => (t.2 : ℤ) * kraw r.m t.1 z).sum -
    (r.den : ℤ) * 4^(z + (r.m-z)%2)

/-- Four times the scaled lower numerator, so no rounding occurs. -/
def Row.numerator (r : Row) : ℤ :=
  4 * (r.den : ℤ) * 4^r.m -
    (r.a.zipIdx.map fun t =>
      t.1 * (binom r.m t.2 : ℤ) * ((5 : ℤ)^(r.rank-t.2) - 1)).sum -
    (r.corrections.map fun t =>
      (t.2 : ℤ) * (binom r.m t.1 : ℤ) * 4^t.1).sum

def Row.checkBound (r : Row) : Bool :=
  decide (r.den > 0 ∧ r.a.length ≤ r.rank + 1 ∧
    4 * (r.den : ℤ) * 5^r.rank * r.lower ≤ r.numerator)

/-- The rows of the character table, with the `l=5,7` rows scaled. -/
def rows : List Row := [
  ⟨3, 5, 1, [4], [], 40⟩,
  ⟨4, 7, 1, [4,30], [], 120⟩,
  ⟨5, 9, 1, [4,255], [], 304⟩,
  ⟨5, 9, 1, [224,-220,280], [], 364⟩,
  ⟨5, 10, 1, [700,-680,680], [], 196⟩,
  ⟨6, 11, 1, [1560,-1550,1610], [], 925⟩,
  ⟨6, 12, 4, [-5400,11600,-14400,13200], [(5,7)], 580⟩,
  ⟨6, 13, 1, [4,0,60,1090,-3684,8180], [], 425⟩,
  ⟨7, 13, 1, [64,2200,-4400,6600], [], 2530⟩,
  ⟨7, 14, 1, [32100,-32000,32000,-29100,20650], [], 1647⟩,
  ⟨7, 15, 16, [-30400,75200,-160000,308000,-478400,539200], [(7,5)], 933⟩,
  ⟨8, 16, 1, [2106,29280,-58550,88060,-104660,85890], [], 5002⟩
]

def Row.passes (r : Row) : Bool :=
  r.checkBound && (List.range (r.m-3)).all fun z => decide (0 ≤ r.slack z)

set_option maxHeartbeats 4000000 in
theorem table : rows.all Row.passes = true := by decide +kernel

def lastRow : Row :=
  ⟨8,17,10000,[-86733,162144,-266116,364848,-378661,232060].map (10000 * ·),
    [(7,82685),(8,38030),(9,7593),(12,118)],2194⟩

/- Full signed list of floor corrections ordered from z=0 up to z=13. -/
set_option maxHeartbeats 4000000 in
theorem seventeen : lastRow.checkBound = true ∧
    (List.range 14).map (fun z => lastRow.slack z / (10000 * 5^9)) =
      [0,0,0,0,0,0,0,0,0,1,4,17,0,-22] := by decide +kernel

theorem count_after_overlap (a : ℤ) : 2048 < 2194 + a*(a-1) - 22*a := by
  nlinarith [sq_nonneg (2*a-23)]

#print axioms binom_eq
#print axioms table
#print axioms seventeen
#print axioms count_after_overlap
end AJT.Certificates
