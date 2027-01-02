import Direct.SectionPriceSplice
import Direct.SectionSpliceSupport

/-!
# The squared influence bound for monotone targets

On the Boolean cube the signed coordinate functions are orthogonal. The
unnormalized correlation with a signed monotone target equals the exact
count of words witnessing a changing edge. Cauchy–Schwarz bounds the sum
of the squared counts by the square of the cube size.
-/

open Finset UniformBarrier Direct.Section.Splice
namespace Direct.Section.Price

variable {I : Type} [DecidableEq I] {f : Event I}

def sign (b : Bool) : ℤ := if b then 1 else -1

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> decide

theorem sign_flip (b : Bool) : sign (!b) = -sign b := by cases b <;> decide

def toggle (i : I) (x : Input I) := pin i (!x i) x

theorem toggle_toggle (i : I) (x : Input I) : toggle i (toggle i x) = x := by
  funext j
  by_cases e : j = i <;> simp [toggle, pin, e]

def exchange (i : I) : Input I ≃ Input I :=
  ⟨toggle i, toggle i, toggle_toggle i, toggle_toggle i⟩

theorem pair_count (up : Monotone f) (i : I) (x : Input I) :
    sign (f x) * sign (x i) + sign (f (toggle i x)) * sign (toggle i x i) =
      if edge f i x = true then 2 else 0 := by
  have order : f (pin i false x) ≤ f (pin i true x) := by
    apply up
    intro j
    by_cases e : j = i <;> simp [pin, e]
  have same : pin i (x i) x = x := by
    funext j
    by_cases e : j = i <;> simp [pin, e]
  have other : toggle i x i = !x i := by simp [toggle, pin]
  rw [other, congrArg f same.symm]
  have tbl : ∀ a b t : Bool, a ≤ b →
      sign (if t then b else a) * sign t + sign (if t then a else b) * sign (!t) =
        if (a ^^ b) = true then 2 else 0 := by decide
  have h := tbl _ _ (x i) order
  cases hx : x i <;> simpa only [hx, toggle, edge, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, if_false, if_true] using h

variable [Fintype I]

/-- The level-one correlation without dividing by the number of inputs. -/
def correlation (v : Input I → ℤ) (i : I) := ∑ x, v x * sign (x i)

theorem correlation_count (up : Monotone f) (i : I) :
    correlation (sign ∘ f) i = ((solutions (edge f i)).card : ℤ) := by
  have shift := Equiv.sum_comp (exchange i) (fun x => sign (f x) * sign (x i))
  have total : correlation (sign ∘ f) i + correlation (sign ∘ f) i =
      ((solutions (edge f i)).card : ℤ) * 2 := by
    simp only [correlation, Function.comp_apply]
    conv_lhs => rhs; rw [← shift]
    rw [← sum_add_distrib]
    change (∑ x, (sign (f x) * sign (x i) +
      sign (f (toggle i x)) * sign (toggle i x i))) = _
    simp only [pair_count up]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  omega

theorem orthogonal (i j : I) :
    correlation (fun x => sign (x i)) j =
      if i = j then (Fintype.card (Input I) : ℤ) else 0 := by
  by_cases e : i = j
  · subst j
    simp [correlation, ← sq, sign_sq]
  rw [if_neg e]
  have shift := Equiv.sum_comp (exchange i) (fun x => sign (x i) * sign (x j))
  have cancel (x : Input I) :
      sign (exchange i x i) * sign (exchange i x j) = -(sign (x i) * sign (x j)) := by
    change sign (toggle i x i) * sign (toggle i x j) = _
    simp [toggle, pin, Ne.symm e, sign_flip]
  simp only [cancel, sum_neg_distrib] at shift
  change (∑ x : Input I, sign (x i) * sign (x j)) = 0
  omega

def linear (w : I → ℤ) (x : Input I) := ∑ i, w i * sign (x i)

theorem pairing (v : Input I → ℤ) (w : I → ℤ) :
    ∑ x, v x * linear w x = ∑ i, w i * correlation v i := by
  simp only [linear, correlation, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem correlation_linear (w : I → ℤ) (j : I) :
    correlation (linear w) j = w j * Fintype.card (Input I) := by
  simp only [correlation, linear, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum]
  change (∑ i, w i * correlation (fun x => sign (x i)) j) = _
  simp [orthogonal]

theorem bessel (f : Event I) :
    ∑ i, correlation (sign ∘ f) i ^ 2 ≤ (Fintype.card (Input I) : ℤ) ^ 2 := by
  let v := sign ∘ f
  let w := correlation v
  let N : ℤ := Fintype.card (Input I)
  let S := ∑ i, w i ^ 2
  have lhs : ∑ x, v x * linear w x = S := by
    rw [pairing]
    simp only [S, w, sq]
  have labels : ∑ x, v x ^ 2 = N := by simp [v, sign_sq, N]
  have norm : ∑ x, linear w x ^ 2 = S * N := by
    simp only [sq]
    rw [pairing]
    simp only [correlation_linear, ← mul_assoc, ← sum_mul, S, N, sq]
  have cs := sum_mul_sq_le_sq_mul_sq univ v (linear w)
  rw [lhs, labels, norm, mul_left_comm, ← sq, mul_comm S] at cs
  change S ≤ N ^ 2
  by_contra! h
  have pos := lt_of_le_of_lt (sq_nonneg N) h
  exact (not_lt_of_ge cs) (by rw [sq S]; exact mul_lt_mul_of_pos_right h pos)

theorem squared_influence (up : Monotone f) :
    ∑ i, (solutions (edge f i)).card ^ 2 ≤ (2 ^ Fintype.card I) ^ 2 := by
  have h := bessel f
  simp only [correlation_count up, Input, Fintype.card_fun, Fintype.card_bool] at h
  exact_mod_cast h

end Direct.Section.Price
