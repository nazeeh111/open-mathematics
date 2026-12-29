import Barrier.Cube
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators

/-!
A cost certificate on partial assignments. A read replaces one unset
entry by a fair bit. Its effect on the potential is bounded at both
branches together. All probabilities are rational.
-/
open Finset UniformBarrier
open scoped BigOperators
noncomputable section

namespace Direct.UniformCost

abbrev Pin := Option Bool
abbrev Box (I : Type) := I → Pin
def blank {I : Type} : Box I := fun _ => none
def full {I : Type} (x : Input I) : Box I := fun i => some (x i)
def sign (b : Bool) : ℚ := if b then 1 else -1
def amount : Pin → ℚ
  | none => 0
  | some _ => 1

variable {I : Type} [DecidableEq I]

def set (r : Box I) (i : I) (b : Bool) : Box I :=
  Function.update r i (some b)

/-- Values of the three basic restriction operations. Materialize
their defining equations here so independent importers need not
generate further copies for kernel replay. -/
theorem basic (x : Input I) (i : I) (b : Bool) :
    blank i = none ∧ full x i = some (x i) ∧ set (full x) i b i = some b := by
  simp [blank,full,set]

structure Bound (f : Input I → Bool) (K : ℚ) where
  bias : Box I → ℚ
  pay : Box I → ℚ
  nonneg : 0 ≤ K
  bounded (r) : |bias r| ≤ 1
  start : bias blank = 0
  initial : pay blank = 0
  atEnd (x) : bias (full x) = sign (f x)
  cover (r) : K * |bias r| ≤ pay r
  mart (r i) : r i = none →
    bias (set r i false) + bias (set r i true) = 2 * bias r
  price (r i) : r i = none →
    pay (set r i false) + pay (set r i true) ≤ 2 * pay r + 2

/-- Distribution of a partial assignment representing a signed mean.
A zero bias is represented by an unset bit. -/
def atom (x : ℚ) : Pin → ℚ
  | none => 1 - |x|
  | some false => (|x| - x) / 2
  | some true  => (|x| + x) / 2

theorem atom_sum (x : ℚ) : (∑ b : Pin, atom x b) = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [atom]
  ring

theorem atom_pos {x : ℚ} (h : |x| ≤ 1) (b : Pin) : 0 ≤ atom x b := by
  rcases b with _ | (_ | _) <;> simp only [atom] <;>
    linarith [le_abs_self x, neg_le_abs x]

theorem atom_zero (b : Pin) : atom 0 b = if b = none then 1 else 0 := by
  rcases b with _ | (_ | _) <;> norm_num [atom] <;> decide

theorem atom_sign (v : Bool) (b : Pin) :
    atom (sign v) b = if b = some v then 1 else 0 := by
  cases v <;> rcases b with _ | (_ | _) <;> norm_num [atom, sign, abs_one] <;> decide

variable [Fintype I]

def mass (x : I → ℚ) (r : Box I) : ℚ := ∏ i, atom (x i) (r i)

def extend (A : Box I → ℚ) (x : I → ℚ) : ℚ :=
  ∑ r, mass x r * A r

theorem mass_sum (x : I → ℚ) : ∑ r, mass x r = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun i : I => atom (x i))]
  simp only [atom_sum, prod_const_one]

omit [DecidableEq I] in
theorem mass_pos {x : I → ℚ} (hx : ∀ i, |x i| ≤ 1) (r : Box I) :
    0 ≤ mass x r := prod_nonneg fun i _ => atom_pos (hx i) _

theorem extend_exact (A : Box I → ℚ) (x : I → ℚ) (r : Box I)
    (h : ∀ i b, atom (x i) b = if b = r i then 1 else 0) : extend A x = A r := by
  unfold extend
  rw [sum_eq_single r]
  · simp [mass,h]
  · intro s _ hs
    have ne : ∃ i, s i ≠ r i := not_forall.mp (fun e => hs (funext e))
    obtain ⟨i,hi⟩ := ne
    rw [show mass x s = 0 from prod_eq_zero (mem_univ i) (by rw [h,if_neg hi]),zero_mul]
  exact fun h => (h (mem_univ _)).elim

theorem extend_zero (A : Box I → ℚ) :
    extend A (fun _ => 0) = A blank :=
  extend_exact _ _ _ fun _ => atom_zero

theorem extend_sign (A : Box I → ℚ) (x : Input I) :
    extend A (fun i => sign (x i)) = A (full x) :=
  extend_exact _ _ _ fun _ => atom_sign _

theorem extend_abs (A : Box I → ℚ) {x : I → ℚ} (hx : ∀ i, |x i| ≤ 1) :
    |extend A x| ≤ extend (fun r => |A r|) x := by
  unfold extend
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro r _
  rw [abs_mul,abs_of_nonneg (mass_pos hx r)]

theorem extend_bounded (A : Box I → ℚ) {x : I → ℚ} (hx : ∀ i, |x i| ≤ 1)
    (h : ∀ r, |A r| ≤ 1) : |extend A x| ≤ 1 := by
  refine (extend_abs _ hx).trans ?_
  calc
    _ ≤ ∑ r, mass x r := sum_le_sum fun r _ =>
      mul_le_of_le_one_right (mass_pos hx r) (h r)
    _ = 1 := mass_sum x

theorem extend_cover {A P : Box I → ℚ} {K : ℚ} {x : I → ℚ}
    (pos : 0 ≤ K) (hx : ∀ i, |x i| ≤ 1) (h : ∀ r, K * |A r| ≤ P r) :
    K * |extend A x| ≤ extend P x := by
  refine (mul_le_mul_of_nonneg_left (extend_abs _ hx) pos).trans ?_
  unfold extend
  rw [mul_sum]
  apply sum_le_sum
  intro r _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h r) (mass_pos hx r)

theorem abs_gain {x y z : ℚ} (mean : y + z = 2*x) :
    0 ≤ |y| + |z| - 2*|x| := by
  have a := abs_add_le y z
  rw [mean,abs_mul,abs_of_nonneg (by norm_num : (0:ℚ) ≤ 2)] at a
  exact sub_nonneg.mpr a

/-- For one coordinate, the increment of the interpolation is the
curvature of the table times the extra probability of revealing a bit. -/
theorem atom_change (A : Pin → ℚ) {x y z : ℚ} (mean : y+z = 2*x) :
    (∑ b, atom y b * A b) + (∑ b, atom z b * A b) - 2*(∑ b, atom x b * A b) =
    (|y|+|z|-2*|x|) * (A (some false)+A (some true)-2*A none) / 2 := by
  simp only [Fintype.sum_option,Fintype.sum_bool,atom]
  have e : z = 2*x-y := by linarith
  rw [e]
  ring

end Direct.UniformCost
