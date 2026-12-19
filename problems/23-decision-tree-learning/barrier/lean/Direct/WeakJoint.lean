import Direct.WeakTransform

/-! Joint tail bound by disintegration into tag, slot and primary averages. -/

open Finset Direct.Coding
open scoped Classical
noncomputable section
namespace Direct.Weak
set_option maxHeartbeats 1900000

variable {J X : Type} [Fintype J] [Fintype X]
  {B I : J → Type} [∀ j, Fintype (B j)] [∀ j, Fintype (I j)]

def eligible (w u : ∀ j, B j) := univ.filter fun j => u j = w j

omit [∀ j, Fintype (B j)] in
theorem matched (w u : ∀ j, B j) (p : J → ℚ) :
    (∏ j : eligible w u, (1 - p j)) = ∏ j, weight w p j (u j) := by
  rw [univ_eq_attach,prod_attach (eligible w u) (fun j => 1 - p j)]
  unfold eligible weight
  rw [prod_filter]

/-- The slot signs are measured only on the rows whose primary words match.
The tag bias bounds the conditional signed sum, fiber by fiber. -/
theorem joint_contraction (w : ∀ j, B j)
    (y : ∀ u : ∀ j, B j, ∀ j : eligible w u, X → I j → Bool)
    (F : (∀ j, B j) → X → ℚ) {Z r z : ℚ}
    (hn : 0 ≤ Z) (hr : 0 ≤ r)
    (hw : ∀ j, (1+r)^Fintype.card (I j) ≤ 3/2)
    (hz : ∀ j, Fintype.card (B j) * z ≤ cost (Fintype.card (I j))/2)
    (slots : ∀ u, ∀ S : ∀ j : eligible w u, Finset (I j),
      |∑ x, ∏ j, mon (y u j x) (S j)| ≤
      (Fintype.card X : ℚ) * r^(∑ j, (S j).card))
    (tags : ∀ u x, |F u x| ≤ Z * ∏ j, penalty (y u j x)) :
    |∑ u, ∑ x, F u x| ≤
      Z * Fintype.card X * Fintype.card (∀ j, B j) * (1-z)^Fintype.card J := by
  have hp (j : J) : cost (Fintype.card (I j))/2 ≤ (Fintype.card (B j) : ℚ) := by
    have p : 0 < Fintype.card (B j) := Fintype.card_pos_iff.mpr ⟨w j⟩
    have p' : (1:ℚ) ≤ Fintype.card (B j) := by exact_mod_cast p
    linarith [(cost_le (Fintype.card (I j))).2]
  apply primary_bound w (fun j => cost (Fintype.card (I j))/2)
    (fun u => ∑ x, F u x) (mul_nonneg hn (by positivity)) hp hz
  intro u
  have sm := soft_moment (I := fun j : eligible w u => I j)
    (y u) r hr (fun j => hw j) (slots u)
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum fun x _ => tags u x)
  rw [← mul_sum,mul_assoc,← matched]
  apply mul_le_mul_of_nonneg_left _ hn
  apply le_trans (le_abs_self _)
  exact sm

theorem width_cost {p l W : ℕ} (h : p+l ≤ W) :
    (2:ℚ)^p * (1/(4*2^W)) ≤ cost l/2 := by
  have e : (2:ℚ)^(p+l) ≤ 2^W := pow_le_pow_right₀ (by norm_num) h
  rw [pow_add] at e
  unfold cost
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Averaging over a finite domain. Unnormalized input from the affine
character calculation, converted to the weight of one subset. -/
theorem normalize {s k : ℕ} {v : ℤ} {n : ℕ}
    (h : |v| * (2:ℤ)^(s*k) ≤ n) :
    |(v:ℚ)| ≤ (n:ℚ) * (1/2^s)^k := by
  rw [one_div,inv_pow,← pow_mul,← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast h

end Direct.Weak
