import Cubic.Estimates
import Cubic.LocalHolder

/-! Pass from finite weighted Hölder to the integer moments used by the graph induction. -/

noncomputable section
namespace Cubic
open Finset
variable {I S : Type*} [Fintype S]

/-- Pull constant factors out of the sum. They may be zero, so this
step uses multiplication only. -/
private theorem restore_constants
    (hpos : ∀ (t : Finset I) (m : S → ℝ) (f : I → S → ℝ) (p c : I → ℝ),
      (∀ x, 0 ≤ m x) → (∀ i ∈ t, Estimate m (f i) (p i) (c i)) →
      (∀ i ∈ t, 0 < p i) → (∑ i ∈ t, p i) = 1 →
      (∑ x, m x * ∏ i ∈ t, f i x) ≤ ∏ i ∈ t, c i) :
    ProductRule I S := by
  intro t m f p c hm hf hs
  let s := t.filter fun i => 0 < p i
  let z := t.filter fun i => ¬ 0 < p i
  have hz (i) (hi : i ∈ z) : p i = 0 ∧ ∀ x, f i x = c i := by
    obtain ⟨hit, hi'⟩ := mem_filter.mp hi
    rcases (hf i hit).val with h | ⟨n, hn, hn', _⟩
    · exact h
    · rw [hn'] at hi'
      exact (hi' (one_div_pos.mpr (by exact_mod_cast hn))).elim
  have hsum : ∑ i ∈ s, p i = 1 := by
    have hz' : ∑ i ∈ z, p i = 0 := sum_eq_zero fun i hi => (hz i hi).1
    have split : (∑ i ∈ s, p i) + ∑ i ∈ z, p i = ∑ i ∈ t, p i :=
      sum_filter_add_sum_filter_not t (fun i => 0 < p i) p
    rwa [hz', add_zero, hs] at split
  have hprod (x) : (∏ i ∈ t, f i x) = (∏ i ∈ s, f i x) * (∏ i ∈ z, c i) := by
    rw [← prod_filter_mul_prod_filter_not t (fun i => 0 < p i) (fun i => f i x)]
    exact congrArg ((∏ i ∈ s, f i x) * ·) (prod_congr rfl fun i hi => (hz i hi).2 x)
  calc
    _ = (∑ x, m x * ∏ i ∈ s, f i x) * ∏ i ∈ z, c i := by
      rw [sum_mul]
      exact sum_congr rfl fun x _ => by rw [hprod x, mul_assoc]
    _ ≤ (∏ i ∈ s, c i) * ∏ i ∈ z, c i :=
      mul_le_mul_of_nonneg_right
        (hpos s m f p c hm (fun i hi => hf i (mem_filter.mp hi).1)
          (fun i hi => (mem_filter.mp hi).2) hsum)
        (prod_nonneg fun i hi => (hf i (mem_filter.mp hi).1).cn)
    _ = _ := prod_filter_mul_prod_filter_not t (fun i => 0 < p i) c

/-- Weighted Hölder with integral moment orders and arbitrary constant factors. -/
theorem product_rule : ProductRule I S := by
  apply restore_constants
  intro t m f p c hm hf hp hs
  refine prod_holder t m f p c hm (fun i hi => (hf i hi).nn) hp
    (fun i hi => (hf i hi).cn) hs ?_
  intro i hi
  obtain ⟨n, _, hn, hb⟩ := (hf i hi).val.resolve_left (fun h => (hp i hi).ne' h.1)
  simpa only [hn, one_div, inv_inv, Real.rpow_natCast] using hb

end Cubic
