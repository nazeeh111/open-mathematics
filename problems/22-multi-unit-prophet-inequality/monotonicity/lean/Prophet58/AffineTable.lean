import Mathlib.Data.Nat.Basic

/-! Integer tests for one grid with a free interval of choices.
Rows of samples and the common displacements are packed as naturals.
No correctness of the proposed numbers is assumed. -/
namespace Prophet58.Affine.Grid

def P : ℕ := 1000000
def J : ℕ := 1000000000
def S : ℕ := 1000000000000
def T : ℕ := 1000000000000000

def read (row i : ℕ) := (row >>> (64*i)) % 18446744073709551616

def scan (test : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => test n && scan test n

/-- n+1 bounds the rejection budget, R is the number of intervals per
unit of the state, and the prices are a/P and q/P. -/
structure Data where
  n : ℕ
  R : ℕ
  a : ℕ
  q : ℕ
  jumps : ℕ
  rows : List ℕ

namespace Data

def last (d : Data) := d.R*d.n
def row (d : Data) (b : ℕ) := d.rows[b]?.getD 0
def root (d : Data) := read (d.row d.n) d.last

def left (d : Data) (i : ℕ) := (P-d.a)*read d.jumps i
def right (d : Data) (i : ℕ) := d.q*read d.jumps i

def jump (d : Data) (i : ℕ) : Bool :=
  let g := read d.jumps i
  let X := i*T - d.R*d.left i
  let Y := i*T+d.R*(d.a*g) - d.R*T
  decide (g = J) ||
    (decide (g ≤ J) && decide (d.R*d.left i < i*T) &&
     decide (d.R*T ≤ i*T+d.R*(d.a*g)) &&
     decide (X^(d.n+1)*d.n^d.n ≤ Y^d.n*(d.n+1)^(d.n+1)*(d.R*T)))

def interpolate (bits u : ℕ) :=
  (T-u%T)*read bits (u/T)+(u%T)*read bits (u/T+1)

def node (d : Data) (prior current i : ℕ) : Bool :=
  let v := d.left i
  let w := d.right i
  let l := i*T-d.R*v
  let r := i*T+d.R*w-d.R*T
  let c := read current i
  decide (read prior (i-d.R) ≤ c) &&
  decide (r ≤ i*T) &&
  decide (w*interpolate current l + v*interpolate prior r ≤ (v+w)*T*c)

def certificate (d : Data) : Bool :=
  decide (0 < d.R) && decide (0 < d.n) &&
  decide (0 < d.a) && decide (d.a < P) &&
  decide (d.a ≤ d.q) && decide (d.q ≤ P) &&
  scan (fun i => decide (i*S ≤ d.R*read (d.row 0) i)) (d.last+1) &&
  scan d.jump (d.last+1) &&
  scan (fun b => scan (d.node (d.row b) (d.row (b+1))) (d.last+1)) d.n

end Data

theorem read_scan {test : ℕ → Bool} {n : ℕ} (h : scan test n = true)
    {i : ℕ} (hi : i < n) : test i = true := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|l
    · exact h.1
    exact ih h.2 l

end Prophet58.Affine.Grid
