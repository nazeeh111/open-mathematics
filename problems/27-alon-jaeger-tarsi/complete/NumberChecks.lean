import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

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

/-- The strengthened bound for ten labels used in the odd gap theorem. -/
def tenRow : Row := ⟨5, 10, 1, [1,123,-231,579], [], 243⟩

theorem further : tenRow.passes = true ∧ 4 * 243 * 5^5 < tenRow.numerator := by
  decide +kernel

def lastRow : Row :=
  ⟨8,17,3,[-45370,95920,-167350,238800,-255640,162800].map (3 * ·),
    [(7,15),(8,6),(9,1)],3396⟩

/- The factor of three is already included in this row. Dividing by 5^9
gives the corrections for three times the number of witnesses. -/
set_option maxHeartbeats 4000000 in
theorem seventeen :
    lastRow.numerator = 4 * 19903252622 ∧
    10190 * 4 * 5^9 < lastRow.numerator ∧
    (List.range 14).map (fun z => lastRow.slack z / (5^9)) =
      [0,0,0,0,0,0,0,0,0,3,9,35,-31,-54] := by decide +kernel

/-- The integer tangent inequality for the sum over coordinate pairs. -/
theorem tangent (r s : ℤ) :
    18*r + 10*s - 30 ≤ 4*r*(r-1) + 4*r*s + s*(s-1) := by
  by_cases h : 2*r+s ≤ 5
  · nlinarith [mul_nonneg (show 0 ≤ 5-(2*r+s) by omega)
                           (show 0 ≤ 6-(2*r+s) by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ (2*r+s)-5 by omega)
                           (show 0 ≤ (2*r+s)-6 by omega)]

/-- Contributions with a fixed six-element and seven-element union. -/
theorem six (f g : ℕ) (h : 2*f+g = 6) :
    2*f*(f-1) + 6*f*g ≤ 24*f := by
  have hf : f ≤ 3 := by omega
  have hg : g ≤ 6 := by omega
  interval_cases f <;> interval_cases g <;> first | decide | omega

theorem seven (f g : ℕ) (h : 3*f+2*g ≤ 7) :
    4*f*g + 3*g*(g-1) ≤ 18 := by
  have hf : f ≤ 2 := by omega
  have hg : g ≤ 3 := by omega
  interval_cases f <;> interval_cases g <;> first | decide | omega

/-- Combine the signed inequality and the incidence inequality from the paper. -/
theorem count_after_overlap (n a b c d e : ℕ)
    (hcount : 10190 + 3*e + 9*d + 35*c < 3*n + 31*b + 54*a)
    (hpairs : 54*a + 35*b ≤ 2040 + 24*c + 9*d + 3*e) :
    2717 ≤ n := by omega

#print axioms binom_eq
#print axioms table
#print axioms further
#print axioms seventeen
#print axioms tangent
#print axioms six
#print axioms seven
#print axioms count_after_overlap
end AJT.Certificates
