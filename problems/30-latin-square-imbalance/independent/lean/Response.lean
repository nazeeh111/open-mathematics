import Balance

/-! Integer response formulas for a permutation of the positions. -/
namespace Balance.Response
open Finset
variable {α : Type*} [Fintype α]

def variation (σ : Equiv.Perm α) (f : α → ℤ) :=
  ∑ x, |f x - f (σ x)|

def against (f z : α → ℤ) (x y : α) := if f x < f y then z x else 0

theorem pair_change (a b u v : ℤ) (hne : a ≠ b)
    (same : a < b ↔ a+u < b+v) :
    |(a+u)-(b+v)| - |a-b| = u+v -
      2*((if a < b then u else 0) + if b < a then v else 0) := by
  rw [abs_eq_max_neg, abs_eq_max_neg]
  split_ifs <;> omega

/-- The two oriented costs suffice, provided that the order along an edge
does not change and the total displacement is zero. -/
theorem linear (σ : Equiv.Perm α) (f z : α → ℤ)
    (hne : ∀ x, f x ≠ f (σ x))
    (same : ∀ x, f x < f (σ x) ↔ f x + z x < f (σ x) + z (σ x))
    (hz : ∑ x, z x = 0) :
    variation σ (f+z) - variation σ f =
      -2 * ∑ x, (against f z x (σ x) + against f z x (σ.symm x)) := by
  have re : ∑ x, against f z (σ x) x = ∑ x, against f z x (σ.symm x) := by
    rw [← Equiv.sum_comp σ (fun x => against f z x (σ.symm x))]
    simp
  have hi : ∑ x, z (σ x) = 0 := (Equiv.sum_comp σ z).trans hz
  have step (x : α) : |(f+z) x - (f+z) (σ x)| - |f x - f (σ x)| =
      z x + z (σ x) - 2*(against f z x (σ x) + against f z (σ x) x) :=
    pair_change _ _ _ _ (hne x) (same x)
  unfold variation
  rw [← sum_sub_distrib]
  simp_rw [step, sum_sub_distrib, ← mul_sum, sum_add_distrib, hz, hi, re]
  ring

/-- Moving the bottom ranks to the top at a cut. -/
theorem crossing (n a b t : ℤ) (ha : 0 ≤ a) (hb : b < n) (h : a < t) (h' : t ≤ b) :
    |(a+n-t)-(b-t)| - |a-b| = n + 2*a - 2*b := by
  rw [abs_eq_max_neg, abs_eq_max_neg]
  omega

def moved (n t a : ℤ) := if a < t then a+n-t else a-t

def edge (n t a b : ℤ) := if a < t then n + 2*a - 2*b else 0

theorem rotate (σ : Equiv.Perm α) (f : α → ℤ) (n t : ℤ)
    (rangeF : ∀ x, 0 ≤ f x ∧ f x < n)
    (isolated : ∀ x, f x < t → t ≤ f (σ x)) :
    variation σ (fun x => moved n t (f x)) - variation σ f =
      ∑ x, (edge n t (f x) (f (σ x)) + edge n t (f x) (f (σ.symm x))) := by
  have point (x : α) :
      |moved n t (f x) - moved n t (f (σ x))| - |f x - f (σ x)| =
        edge n t (f x) (f (σ x)) + edge n t (f (σ x)) (f x) := by
    have h1 := rangeF x
    have h2 := rangeF (σ x)
    have ha := isolated x
    unfold edge moved
    rw [abs_eq_max_neg, abs_eq_max_neg]
    split_ifs <;> omega
  have re : ∑ x, edge n t (f (σ x)) (f x) = ∑ x, edge n t (f x) (f (σ.symm x)) := by
    rw [← Equiv.sum_comp σ (fun x => edge n t (f x) (f (σ.symm x)))]
    simp
  unfold variation
  rw [← sum_sub_distrib]
  simp_rw [point, sum_add_distrib, re]

end Balance.Response
