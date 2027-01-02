import Direct.SectionTransferFiber
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Marginals with at most half their uniform frequency

At a distinguished assignment, halve the uniform weight and then normalize
the whole local distribution. If this assignment is at most half as frequent
on the event as on the full product, the average log of the resulting density
ratio on the event is at least one tenth of its uniform frequency.

Multiplication across disjoint components gives a density of mean one.
The total average log on an event of probability at least `2^(-T)` is at most
`T * log 2`. This gives the factor eight without an entropy library.
-/

open Finset Real
open scoped Classical
noncomputable section
namespace Direct.Section.Transfer

private theorem log_two_bound : Real.log 2 ≤ 4 / 5 := by
  rw [show (2 : ℝ) = 6 / 5 * (5 / 4) * (4 / 3) by norm_num,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  exact (add_le_add (add_le_add (log_le_sub_one_of_pos (by positivity))
    (log_le_sub_one_of_pos (by positivity))) (log_le_sub_one_of_pos (by positivity))).trans
      (by norm_num)

variable {X Y : Type} [Fintype X]

private def normFactor (X : Type) [Fintype X] : ℝ := 1 - (1 / 2) / (Fintype.card X : ℝ)

private theorem card_pos_real (c : X) : 0 < (Fintype.card X : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨c⟩)

private theorem norm_pos (c : X) : 0 < normFactor X := by
  have h : (1 : ℝ) ≤ Fintype.card X := by
    exact_mod_cast (show 1 ≤ Fintype.card X from Fintype.card_pos_iff.mpr ⟨c⟩)
  exact sub_pos.mpr ((div_lt_one (card_pos_real c)).mpr (lt_of_lt_of_le (by norm_num) h))

private def factor (c x : X) : ℝ := (1 - if x = c then 1 / 2 else 0) / normFactor X

private theorem factor_pos (c x : X) : 0 < factor c x := by
  apply div_pos _ (norm_pos c)
  split <;> norm_num

private theorem sum_factor (c : X) : (∑ x, factor c x) = (Fintype.card X : ℝ) := by
  unfold factor
  rw [← Finset.sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    sum_ite_eq', if_pos (mem_univ _), div_eq_iff (norm_pos c).ne']
  rw [normFactor, mul_sub, mul_one, mul_div_cancel₀ _ (card_pos_real c).ne']

private theorem log_factor (c x : X) :
    (1 / 2) / (Fintype.card X : ℝ) - (if x = c then 4 / 5 else 0) ≤ log (factor c x) := by
  have h := log_le_sub_one_of_pos (norm_pos c)
  have norm : (1 / 2) / (Fintype.card X : ℝ) ≤ -log (normFactor X) := by
    unfold normFactor at h ⊢
    linarith only [h]
  by_cases eq : x = c
  · rw [if_pos eq, factor, if_pos eq, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num,
      log_div (by positivity) (norm_pos c).ne', log_inv]
    linarith only [norm, log_two_bound]
  · rw [if_neg eq, factor, if_neg eq, sub_zero, sub_zero,
      log_div one_ne_zero (norm_pos c).ne', log_one, zero_sub]
    exact norm

private theorem log_gain (G : Finset Y) (f : Y → X) (c : X)
    (rare : 2 * Fintype.card X * #(G.filter fun y => f y = c) ≤ #G) :
    (#G : ℝ) * ((Fintype.card X : ℝ)⁻¹ / 10) ≤ ∑ y ∈ G, log (factor c (f y)) := by
  let H := G.filter fun y => f y = c
  let q : ℝ := (1 / 2) / (Fintype.card X : ℝ)
  have bound : (#H : ℝ) ≤ (#G : ℝ) * q := by
    have h : 2 * (Fintype.card X : ℝ) * #H ≤ #G := by exact_mod_cast rare
    rw [show q = (1 / 2) / (Fintype.card X : ℝ) from rfl, ← mul_div_assoc,
      le_div_iff₀ (card_pos_real c)]
    linarith only [h]
  calc
    _ = (#G : ℝ) * q - (#G : ℝ) * q * (4 / 5) := by unfold q; ring
    _ ≤ (#G : ℝ) * q - (#H : ℝ) * (4 / 5) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right bound (by positivity)) _
    _ = ∑ y ∈ G, (q - (if f y = c then 4 / 5 else 0)) := by
      rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun y _ => log_factor c (f y)

private theorem log_cap [Fintype Y] (G : Finset Y) {T : ℕ}
    (dense : Fintype.card Y ≤ 2 ^ T * #G) (W : Y → ℝ)
    (pos : ∀ y, 0 < W y) (mass : (∑ y, W y) = (Fintype.card Y : ℝ)) :
    (∑ y ∈ G, log (W y)) ≤ (#G : ℝ) * ((T : ℝ) * (4 / 5)) := by
  have total : (∑ y ∈ G, W y) / 2 ^ T ≤ (#G : ℝ) := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ G) (fun y _ _ => (pos y).le)).trans ?_
    rw [mass]
    exact_mod_cast dense
  have term (y) : log (W y) ≤ W y / 2 ^ T - 1 + (T : ℝ) * (4 / 5) := by
    have le := log_le_sub_one_of_pos (div_pos (pos y) (show 0 < (2 : ℝ) ^ T by positivity))
    rw [log_div (pos y).ne' (by positivity), log_pow] at le
    exact (sub_le_iff_le_add.mp le).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left log_two_bound (by positivity)))
  refine (sum_le_sum (fun y _ => term y)).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, ← Finset.sum_div, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one]
  exact add_le_of_nonpos_left (sub_nonpos.mpr total)

variable {A V : Type} [DecidableEq A] [Fintype A] {C : A → Type}
    [∀ a, Fintype (C a)] [Fintype V]

private def density (s : Finset A) (z : Point C) (p : Point C × V) : ℝ :=
  ∏ a ∈ s, factor (z a) (p.1 a)

private theorem sum_density (s : Finset A) (z : Point C) :
    (∑ p : Point C × V, density s z p) = (Fintype.card (Point C × V) : ℝ) := by
  let W (a : A) (x : C a) : ℝ := if a ∈ s then factor (z a) x else 1
  have total : (∑ x : Point C, ∏ a, W a (x a)) = (Fintype.card (Point C) : ℝ) := by
    rw [← Fintype.prod_sum W]
    change _ = (Fintype.card ((a : A) → C a) : ℝ)
    rw [Fintype.card_pi, Nat.cast_prod]
    apply prod_congr rfl
    intro a _
    by_cases ha : a ∈ s <;> simp [W, ha, sum_factor]
  have per (v : V) : (∑ x : Point C, density s z (x, v)) = (Fintype.card (Point C) : ℝ) := by
    refine Eq.trans (sum_congr rfl fun x _ => ?_) total
    simp only [density, W, prod_ite_mem, univ_inter]
  rw [Fintype.sum_prod_type_right]
  simp only [per, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  exact mul_comm _ _

/-- A density at least `2^(-T)` allows at most `8T` total uniform weight
of disjoint components with an assignment at half frequency or less. -/
theorem deficit_sum [Nonempty V] {G : Finset (Point C × V)} {T : ℕ}
    (dense : Fintype.card (Point C × V) ≤ 2 ^ T * #G)
    (s : Finset A) (z : Point C)
    (rare : ∀ a ∈ s, 2 * Fintype.card (C a) * #(G.filter fun p => p.1 a = z a) ≤ #G) :
    (∑ a ∈ s, (Fintype.card (C a) : ℝ)⁻¹) ≤ 8 * (T : ℝ) := by
  letI : Nonempty (Point C) := ⟨z⟩
  have pos : 0 < (#G : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le dense))
  have lower : (#G : ℝ) * ((∑ a ∈ s, (Fintype.card (C a) : ℝ)⁻¹) / 10) ≤
      ∑ p ∈ G, log (density s z p) := by
    rw [Finset.sum_div, mul_sum]
    calc
      _ ≤ ∑ a ∈ s, ∑ p ∈ G, log (factor (z a) (p.1 a)) :=
        sum_le_sum fun a ha => log_gain G (fun p => p.1 a) (z a) (rare a ha)
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun p _ => (log_prod s (fun a => factor (z a) (p.1 a))
          (fun _ _ => (factor_pos _ _).ne')).symm
  have upper := log_cap G dense (density s z)
    (fun _ => prod_pos (fun _ _ => factor_pos _ _)) (sum_density s z)
  have le := le_of_mul_le_mul_left (lower.trans upper) pos
  linarith only [le]

end Direct.Section.Transfer
