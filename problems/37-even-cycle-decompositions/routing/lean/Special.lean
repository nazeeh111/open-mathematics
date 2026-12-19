import Cube

/- The specialization step. At each group the input is the polynomial Q_s
on lifted coordinates and the regular denominator times the quotient
series, as in Section 2. The derivative identity relating the groups
to the original polynomial is a hypothesis. -/
namespace Routing.Special
open Routing.Cube

variable {A : Type} [BinaryAdd A]

def sum : List A → A
  | [] => 0
  | x::xs => x + sum xs

def lowerTerms (mul : A → A → A) (d q : Nat → A) (n : Nat) : A :=
  sum ((List.range n).map (fun j => mul (d (n-j)) (q j)))

def product (mul : A → A → A) (d q : Nat → A) (n : Nat) : A :=
  mul (d 0) (q n) + lowerTerms mul d q n

theorem sumZero {J : Type} {S : List J} {f : J → A}
    (h : ∀ x ∈ S, f x = 0) : sum (S.map f) = 0 := by
  induction S with
  | nil => rfl
  | cons j T ih =>
    rw [List.map_cons,sum,h j (by simp),BinaryAdd.left]
    exact ih (fun y hy => h y (List.mem_cons_of_mem j hy))

theorem lowerZero (mul : A → A → A) (r : ∀ a, mul a 0 = 0)
    (d q : Nat → A) (n : Nat) (h : ∀ j, j < n → q j = 0) :
    lowerTerms mul d q n = 0 := by
  apply sumZero
  intro j hj
  simp only [h j (List.mem_range.mp hj), r]

structure Group (A : Type) [BinaryAdd A] (mul : A → A → A) where
  s : Nat
  top : Poly A
  degree : bounded s top
  den : List Bool → Nat → A
  quot : List Bool → Nat → A
  unit : ∀ v : List Bool, v.length = s → ∀ x, mul (den v 0) x = 0 → x = 0
  series : ∀ v : List Bool, v.length = s → quot v s = evalP top v

variable {mul : A → A → A}

theorem groupVanishing (r : ∀ a, mul a 0 = 0) (g : Group A mul)
    (h : ∀ v : List Bool, v.length = g.s →
      ∀ j, product mul (g.den v) (g.quot v) j = 0) :
    coeff g.top = 0 := by
  apply zeroCube g.top g.degree
  intro v hv
  rw [← g.series v hv]
  exact vanishQuotient mul _ (g.unit v hv) (g.quot v)
    (fun n q => lowerTerms mul (g.den v) q n)
    (lowerZero mul r _ _) (h v hv) g.s

/-- A nonzero weighted total implies a nonzero numerator along one
binary direction, allowing zero-dimensional groups. -/
theorem direction (r : ∀ a, mul a 0 = 0) (S : List (Group A mul))
    {derivative : A} (expansion : derivative = sum (S.map (fun g => coeff g.top)))
    (hit : derivative ≠ 0) :
    ∃ g ∈ S, ∃ v : List Bool, v.length = g.s ∧
      ∃ j, product mul (g.den v) (g.quot v) j ≠ 0 := by
  classical
  apply Classical.byContradiction
  intro h
  apply hit
  rw [expansion]
  apply sumZero
  intro g hg
  apply groupVanishing r g
  intro v hv j
  apply Classical.byContradiction
  intro no
  exact h ⟨g,hg,v,hv,j,no⟩

end Routing.Special
