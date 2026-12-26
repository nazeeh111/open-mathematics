import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! A reserve is the number of possible answer strings with the
prescribed counts. The initial number of strings can go up on
merging two classes, even when their levels are only partly known.
The logical tree pays for a class once it asks for a category. -/
namespace CubeTree.Reserve

def w (a b : Nat) := (a+b).choose a

theorem pascal (a b : Nat) : w (a+1) (b+1) = w a (b+1) + w (a+1) b := by
  unfold w
  rw [show a+1+(b+1) = a+(b+1)+1 by omega, Nat.choose_succ_succ',
      show a+1+b = a+(b+1) by omega]

theorem monotone {a b c d : Nat} (x : a ≤ c) (y : b ≤ d) :
    w a b ≤ w c d := by
  unfold w
  calc
    (a+b).choose a ≤ (a+d).choose a := Nat.choose_le_choose _ (by omega)
    _ = (a+d).choose d := Nat.choose_symm_add
    _ ≤ (c+d).choose d := Nat.choose_le_choose _ (by omega)
    _ = _ := Nat.choose_symm_add.symm

theorem combine (a b c d : Nat) : w a b * w c d ≤ w (a+c) (b+d) := by
  induction a generalizing b with
  | zero =>
    rw [show w 0 b = 1 by simp [w], one_mul]
    exact monotone (by omega) (by omega)
  | succ a ih =>
    induction b with
    | zero =>
      rw [show w (a+1) 0 = 1 by simp [w], one_mul]
      exact monotone (by omega) (by omega)
    | succ b jk =>
      rw [pascal, add_mul, show a+1+c = a+c+1 by omega,
          show b+1+d = b+d+1 by omega, pascal (a+c) (b+d)]
      apply Nat.add_le_add
      · rw [show b+d+1 = b+1+d by omega]
        exact ih (b+1)
      · rw [show a+c+1 = a+1+c by omega]
        exact jk

theorem projection {m n t x y : Nat} (s : t ≤ m+n)
    (left : x ≤ t-n) (right : y ≤ t-m) : x+y ≤ t := by omega

theorem joined {a b c d A B : Nat} (x : a+c ≤ A) (y : b+d ≤ B) :
    w a b * w c d ≤ w A B :=
  (combine a b c d).trans (monotone x y)

def q (p n : Nat) := 1+p+n

/-- Count the two signs separately, even for coincident sets. -/
theorem price {p n p₁ p₂ n₁ n₂ : Nat}
    (hp : 1+p ≤ (1+p₁)*(1+p₂)) (hn : 1+n ≤ (1+n₁)*(1+n₂)) :
    q p n ≤ q p₁ n₁ * q p₂ n₂ := by
  have eq : q p₁ n₁ * q p₂ n₂ + 1 =
      (1+p₁)*(1+p₂) + (1+n₁)*(1+n₂) + p₁*n₂ + n₁*p₂ := by
    unfold q
    ring
  unfold q at *
  omega

/-- Pick a nonempty part of a reserve. Its fraction of all strings
is at least its fraction of the comparison leaves. -/
theorem select (l r u v : Nat) (live : 0 < u+v) :
    (0 < u ∧ l*(u+v) ≤ (l+r)*u) ∨ (0 < v ∧ r*(u+v) ≤ (l+r)*v) := by
  by_cases hu : u = 0
  · subst u
    right
    simpa using And.intro (show 0 < v by omega) (Nat.mul_le_mul_right v
      (show r ≤ l+r by omega))
  by_cases hv : v = 0
  · subst v
    left
    simpa using And.intro (show 0 < u by omega) (Nat.mul_le_mul_right u
      (show l ≤ l+r by omega))
  have eq : l*(u+v)+r*(u+v) = (l+r)*u+(l+r)*v := by ring
  omega

/-- The indices are comparison leaves, initial product and remaining
product for unrequested classes, and the future product charged.
Requesting a class removes a full factor from the initial product
and a unit factor from the remainder. Extra tests can cost nothing. -/
inductive Trace : Nat → Nat → Nat → Nat → Prop where
| stop {l p r} : 1 ≤ l → r ≤ p → Trace l p r 1
| spend {l x p r s c} : 0 < s → x*r ≤ l*s → Trace x p s c → Trace l p r c
| request {l p r c} (t : Nat) : Trace l p r c → Trace l (p*t) r (c*t)

theorem paid {l p r c : Nat} (tr : Trace l p r c) : c*r ≤ l*p := by
  induction tr with
  | stop live rem => exact Nat.mul_le_mul live rem
  | @spend l x p r s c pos share _ ih =>
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      c*r*s = c*s*r := by ring
      _ ≤ x*p*r := Nat.mul_le_mul_right r ih
      _ = x*r*p := by ring
      _ ≤ l*s*p := Nat.mul_le_mul_right p share
      _ = l*p*s := by ring
  | @request l p r c t _ ih =>
    calc
      c*t*r = c*r*t := by ring
      _ ≤ l*p*t := Nat.mul_le_mul_right t ih
      _ = l*(p*t) := by ring

theorem path_budget {l p c : Nat} (nonempty : 0 < p) (tr : Trace l p p c) : c ≤ l :=
  Nat.le_of_mul_le_mul_right (paid tr) nonempty

end CubeTree.Reserve
