import CrossSigns
import Counts

/-!
The parity obstruction in reconstructing layers from unlabelled distances.
The proof takes all 333 cross shifts. No multiplier is assumed.
-/

namespace Legendre.LayerParity
open Finset Cross
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

abbrev I := ZMod 333
def count (a b : I → ℤ) : ℤ := ∑ i, product (neg b) (neg a) i % 2

theorem squares (x y : I → ℤ) :
    (∑ s, (product x y s)^2) = ∑ s, corr x s * corr y s := by
  let X := encode x
  let Y := encode y
  have h : ((X * adj Y) * adj (X * adj Y)) (0:I) =
      ((X * adj X) * adj (Y * adj Y)) (0:I) := by
    have r : (X * adj Y) * adj (X * adj Y) =
        (X * adj X) * adj (Y * adj Y) := by
      rw [map_mul, map_mul, adj_adj]
      ring
    rw [r]
  have inner (U V : R 333) : (U * adj V) (0:I) = ∑ i, U i * V i := by
    rw [times]
    apply sum_congr rfl
    intro i _
    rw [adj_apply,zero_sub,neg_neg]
  rw [inner, inner (X * adj X)] at h
  calc
    _ = ∑ i, (X * adj Y) i * (X * adj Y) i := by
      apply sum_congr rfl
      intro i _
      unfold X Y
      rw [raw_product,pow_two]
    _ = _ := by
      rw [h]
      apply sum_congr rfl
      intro i _
      unfold X Y
      rw [raw_product,raw_product,power_self,power_self]

theorem square_bit (t : ℤ) : 4 ∣ t^2 - t%2 := by
  have f : t%2 = 0 ∨ t%2 = 1 := by omega
  let q := t/2
  rcases f with h|h
  · rw [h]
    have e : t = 2*q := by unfold q; omega
    exact ⟨q^2, by rw [e]; ring⟩
  · rw [h]
    have e : t = 2*q+1 := by unfold q; omega
    exact ⟨q^2+q, by rw [e]; ring⟩

theorem zero (a : I → ℤ) (ha : ∀ i, a i = 1 ∨ a i = -1)
    (sa : ∑ i, a i = 1) : corr (neg a) 0 = 166 := by
  have h := bit_corr ha sa 0
  rw [sign_energy a ha] at h
  omega

theorem reflect (x : I → ℤ) (s : I) : corr x (-s) = corr x s := by
  unfold corr
  rw [← Equiv.sum_comp (Equiv.addRight s) (fun j => x j * x (j + -s))]
  apply sum_congr rfl
  intro i _
  simp [mul_comm]

theorem paired (r : I → ℤ) (symm : ∀ i, r (-i) = r i) (z : 4 ∣ r 0)
    (e : ∀ i, i ≠ 0 → 2 ∣ r i) : 4 ∣ ∑ i, r i := by
  let q := fun i : I => if i.val < (-i).val then r i else 0
  have m : 2 ∣ ∑ i, q i := by
    apply dvd_sum
    intro i _
    by_cases h : i = 0
    · simp [q,h]
    simp only [q]
    split
    · exact e i h
    · exact dvd_zero _
  have s : 4 ∣ ∑ i, (q i + q (-i)) := by
    have nq : ∑ i, q (-i) = ∑ i, q i := Equiv.sum_comp (Equiv.neg I) q
    rw [sum_add_distrib,nq]
    omega
  have d : 4 ∣ ∑ i, (r i - (q i + q (-i))) := by
    apply dvd_sum
    intro i _
    by_cases h : i = 0
    · simpa [h,q] using z
    have g : i.val ≠ (-i).val := by
      intro k
      have v : i = -i := by
        simpa using congrArg (fun n : ℕ => (n : I)) k
      have two : (2 : I) * i = 0 := by
        rw [two_mul]
        exact add_eq_zero_iff_eq_neg.mpr v
      have t : (167 : I) * 2 = 1 := by decide
      apply h
      calc
        i = (167 : I) * 2 * i := by rw [t, one_mul]
        _ = 0 := by rw [mul_assoc,two,mul_zero]
    rcases lt_or_gt_of_ne g with w|w
    · simp [q,w,not_lt.mpr w.le]
    · simp [q,w,not_lt.mpr w.le,symm]
  rw [sum_sub_distrib] at d
  omega

theorem four {a b : I → ℤ} (h : IsPair a b) : 4 ∣ count a b := by
  have u : 4 ∣ (∑ i, product (neg b) (neg a) i ^ 2) := by
    rw [squares]
    apply paired
    · intro i
      rw [reflect,reflect]
    · rw [zero b (fun i => (h.1 i).2) h.2.2.1, zero a (fun i => (h.1 i).1) h.2.1]
      decide
    · intro i hi
      have eq := (pair_iff_counts h.1 h.2.1 h.2.2.1).mp h i hi
      have o : 2 ∣ corr (neg b) i ∨ 2 ∣ corr (neg a) i := by omega
      exact o.elim (fun t => dvd_mul_of_dvd_left t _) (fun t => dvd_mul_of_dvd_right t _)
  have v : 4 ∣ ∑ i, (product (neg b) (neg a) i ^ 2 - product (neg b) (neg a) i % 2) :=
    dvd_sum fun _ _ => square_bit _
  rw [sum_sub_distrib] at v
  unfold count
  omega

theorem obstruction {a b : I → ℤ} (h : IsPair a b) :
    ¬ 167 ∣ 2 * (166 - count a b) + 1 := by
  have f := four h
  have lo : 0 ≤ count a b := sum_nonneg fun _ _ => Int.emod_nonneg _ (by decide)
  have hi : count a b ≤ ∑ _ : I, (1:ℤ) := by
    apply sum_le_sum
    intro i _
    omega
  have n : (∑ _ : I, (1:ℤ)) = 333 := by simp [I,ZMod.card]
  omega

end Legendre.LayerParity
