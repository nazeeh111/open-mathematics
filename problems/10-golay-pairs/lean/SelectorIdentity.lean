import Std

namespace GolaySelector

/-- Coefficients indexed by nonnegative powers of the indeterminate. -/
abbrev Coefficients := Nat → Bool

def add (f g : Coefficients) : Coefficients :=
  fun n => f n ^^ g n

/-- Reversal in positions 0 through w, with zero coefficients above that width. -/
def reverse (w : Nat) (f : Coefficients) : Coefficients :=
  fun i => if i ≤ w then f (w - i) else false

def tail (f : Coefficients) : Coefficients :=
  fun i => f (i + 1)

/-- Coefficient of degree n in a product over F₂, by convolution. -/
def mul (f g : Coefficients) : Coefficients
  | 0 => f 0 && g 0
  | n + 1 => (f 0 && g (n + 1)) ^^ mul (tail f) g n

private theorem xor_reorder (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem mul_add_left (f g h : Coefficients) (n : Nat) :
    mul (add f g) h n = (mul f h n ^^ mul g h n) := by
  induction n generalizing f g with
  | zero =>
    simp only [mul, add]
    cases f 0 <;> cases g 0 <;> cases h 0 <;> decide
  | succ n ih =>
    have head : ((f 0 ^^ g 0) && h (n + 1)) =
        ((f 0 && h (n + 1)) ^^ (g 0 && h (n + 1))) := by
      cases f 0 <;> cases g 0 <;> cases h (n + 1) <;> decide
    change (((f 0 ^^ g 0) && h (n + 1)) ^^ mul (add (tail f) (tail g)) h n) = _
    rw [head, ih]
    exact xor_reorder _ _ _ _

private theorem mul_from_right (f g : Coefficients) (n : Nat) :
    mul f g (n + 1) = ((f (n + 1) && g 0) ^^ mul f (tail g) n) := by
  induction n generalizing f with
  | zero =>
    simp only [mul, tail]
    exact Bool.xor_comm _ _
  | succ n ih =>
    rw [mul, ih (tail f), mul]
    change ((f 0 && g (n + 2)) ^^
      ((f (n + 2) && g 0) ^^ mul (tail f) (tail g) n)) =
        ((f (n + 2) && g 0) ^^
          ((f 0 && g (n + 2)) ^^ mul (tail f) (tail g) n))
    simp only [← Bool.xor_assoc]
    rw [Bool.xor_comm (f 0 && g (n + 2))]

private theorem mul_comm (f g : Coefficients) (n : Nat) :
    mul f g n = mul g f n := by
  induction n generalizing f g with
  | zero => exact Bool.and_comm _ _
  | succ n ih =>
    rw [mul, mul_from_right g f, ih (tail f) g]
    rw [Bool.and_comm]

private theorem mul_add_right (f g h : Coefficients) (n : Nat) :
    mul f (add g h) n = (mul f g n ^^ mul f h n) := by
  rw [mul_comm f (add g h), mul_add_left, mul_comm g f, mul_comm h f]

theorem reverse_add (w : Nat) (f g : Coefficients) :
    reverse w (add f g) = add (reverse w f) (reverse w g) := by
  funext i
  unfold reverse add
  by_cases hi : i ≤ w <;> simp [hi]

private theorem cancel_cross_terms (a b c d e : Bool) :
    (((b ^^ c) ^^ (a ^^ d)) ^^ ((b ^^ c) ^^ (d ^^ e))) = (a ^^ e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- For S = U+V and T = V+U*, the correction to ST = JV is
exactly the combined autocorrelation polynomial, where J = S+S*. -/
theorem selector_identity (w : Nat) (u v j : Coefficients)
    (mirror : add (add u v) (reverse w (add u v)) = j) (n : Nat) :
    (mul (add u v) (add v (reverse w u)) n ^^ mul j v n) =
      (mul u (reverse w u) n ^^ mul v (reverse w v) n) := by
  rw [← mirror, reverse_add]
  simp only [mul_add_left, mul_add_right]
  rw [mul_comm v (reverse w u) n, mul_comm v (reverse w v) n]
  exact cancel_cross_terms _ _ _ _ _

/-- A zero combined autocorrelation coefficient gives equality at that degree. -/
theorem selector_eq_of_norm_zero (w : Nat) (u v j : Coefficients)
    (mirror : add (add u v) (reverse w (add u v)) = j) (n : Nat)
    (norm : (mul u (reverse w u) n ^^ mul v (reverse w v) n) = false) :
    mul (add u v) (add v (reverse w u)) n = mul j v n := by
  have h := (selector_identity w u v j mirror n).trans norm
  cases hp : mul (add u v) (add v (reverse w u)) n <;>
    cases hq : mul j v n <;> simp_all

def parity (z : Int) : Bool := decide (z % 2 = 1)

private theorem parity_add (a b : Int) :
    parity (a + b) = (parity a ^^ parity b) := by
  have h := Int.add_emod a b 2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [parity, h, ha, hb]

private theorem parity_mul (a b : Int) :
    parity (a * b) = (parity a && parity b) := by
  have h := Int.mul_emod a b 2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [parity, h, ha, hb]

/-- Integer coefficients of a product of signed rows. -/
def intMul (f g : Nat → Int) : Nat → Int
  | 0 => f 0 * g 0
  | n + 1 => f 0 * g (n + 1) + intMul (fun i => f (i + 1)) g n

def intReverse (w : Nat) (f : Nat → Int) : Nat → Int :=
  fun i => if i ≤ w then f (w - i) else 0

theorem parity_intMul (f g : Nat → Int) (n : Nat) :
    parity (intMul f g n) = mul (parity ∘ f) (parity ∘ g) n := by
  induction n generalizing f with
  | zero => exact parity_mul _ _
  | succ n ih =>
    rw [intMul, parity_add, parity_mul, ih, mul]
    rfl

private theorem parity_intReverse (w : Nat) (f : Nat → Int) :
    parity ∘ intReverse w f = reverse w (parity ∘ f) := by
  funext i
  by_cases hi : i ≤ w <;> simp [intReverse, reverse, hi, parity]

/-- A signed coefficient in {-1,0,1} reduces to its support bit. -/
theorem signed_support (a : Int) (h : a = -1 ∨ a = 0 ∨ a = 1) :
    parity a = decide (a ≠ 0) := by
  rcases h with rfl | rfl | rfl <;> decide

/-- If the two signed autocorrelations cancel at an offset, or their sum at
the central coefficient is even, the selector products agree there. -/
theorem selector_eq_of_even_int_norm (w : Nat) (f g : Nat → Int) (j : Coefficients)
    (mirror : add (add (parity ∘ f) (parity ∘ g))
      (reverse w (add (parity ∘ f) (parity ∘ g))) = j)
    (n : Nat) (norm : (intMul f (intReverse w f) n + intMul g (intReverse w g) n) % 2 = 0) :
    mul (add (parity ∘ f) (parity ∘ g)) (add (parity ∘ g) (reverse w (parity ∘ f))) n =
      mul j (parity ∘ g) n := by
  apply selector_eq_of_norm_zero w _ _ j mirror n
  have even : parity (intMul f (intReverse w f) n + intMul g (intReverse w g) n) = false := by
    simp [parity, norm]
  simpa only [parity_add, parity_intMul, parity_intReverse] using even

theorem selector_eq_of_int_norm (w : Nat) (f g : Nat → Int) (j : Coefficients)
    (mirror : add (add (parity ∘ f) (parity ∘ g))
      (reverse w (add (parity ∘ f) (parity ∘ g))) = j)
    (weight : Int) (even : weight % 2 = 0)
    (norm : ∀ n, intMul f (intReverse w f) n + intMul g (intReverse w g) n =
      if n = w then weight else 0) :
    mul (add (parity ∘ f) (parity ∘ g)) (add (parity ∘ g) (reverse w (parity ∘ f))) =
      mul j (parity ∘ g) := by
  funext n
  apply selector_eq_of_even_int_norm w f g j mirror n
  rw [norm n]
  split
  · exact even
  · decide

#print axioms selector_identity
#print axioms selector_eq_of_norm_zero
#print axioms selector_eq_of_int_norm

end GolaySelector
