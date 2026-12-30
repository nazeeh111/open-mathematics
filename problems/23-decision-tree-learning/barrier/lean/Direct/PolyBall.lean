import Direct.PolyPileSlice
import Direct.PolyGap
import Mathlib.Data.Fintype.Pi

/-! A cover of large drops in the complementary factor produces a bounded
weighted ball in every face through the original input. -/

open Finset
namespace Direct.PolyFlip

variable {I : Type} [DecidableEq I] {D : ℕ} {p q : (I → Bool) → ℝ}

/-- The projection to the face pinning `S` to `x`. -/
def pin (S : Finset I) (x z : I → Bool) : I → Bool :=
  fun i => if i ∈ S then x i else z i

theorem pin_eq {S : Finset I} {x z : I → Bool} (hz : ∀ i ∈ S, z i = x i) :
    pin S x z = z := by
  funext i
  by_cases hi : i ∈ S
  · exact (if_pos hi).trans (hz i hi).symm
  · exact if_neg hi

/-- Pinning and normalizing keep each summand on its original support. -/
theorem degree_pin_div (hq : DegreeLE D q) (S : Finset I) (x : I → Bool) (a : ℝ) :
    DegreeLE D (fun z => q (pin S x z) / a) := by
  obtain ⟨T, s, f, heq, hs⟩ := hq
  refine ⟨T, s, fun t z => f t (pin S x z) / a, ?_, ?_⟩
  · intro z
    simp only [heq, div_eq_mul_inv, sum_mul]
  · intro t ht
    obtain ⟨U, hu, dep⟩ := hs t ht
    refine ⟨U, hu, ?_⟩
    intro u v huv
    apply congrArg (· / a)
    apply dep
    intro i hi
    simp only [pin, huv i hi]

variable [Fintype I]

/-- On a face, maximize the absolute complementary factor, then divide by
its signed value there. The normalized value starts at one. A change of
weight below one cannot lower it by half, hence the original factor has
absolute value at most two. Only the complement needs a degree bound. -/
theorem hasBalls_of_cover {T R : ℝ} (hT : 0 < T)
    (hD : 1 ≤ D) (hq : DegreeLE D q) (x : I → Bool)
    (high : ∀ S : Finset I, (S.card : ℝ) ≤ R → ∃ z, (∀ i ∈ S, z i = x i) ∧ T ≤ |q z|)
    (hprod : ∀ z, |p z * q z| ≤ 1) :
    Direct.PolyPile.HasBalls (fun z => T * p z) x (192 * (D : ℝ)^2) R := by
  classical
  intro S size
  let face := univ.filter (fun y : I → Bool => ∀ i ∈ S, y i = x i)
  have hx : x ∈ face := mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩
  obtain ⟨y, hy, peak⟩ := exists_max_image face (fun z => |q z|) ⟨x, hx⟩
  have fixed : ∀ i ∈ S, y i = x i := (mem_filter.mp hy).2
  obtain ⟨v, hv, hbig⟩ := high S size
  have large : T ≤ |q y| := hbig.trans (peak v (mem_filter.mpr ⟨mem_univ _, hv⟩))
  have pos : 0 < |q y| := hT.trans_le large
  let H (z : I → Bool) := q (pin S x z) / q y
  have norm : H y = 1 := by
    unfold H
    rw [pin_eq fixed, div_self (abs_pos.mp pos)]
  have bounded (z) : |H z| ≤ 1 := by
    unfold H
    rw [abs_div, div_le_one pos]
    apply peak
    exact mem_filter.mpr ⟨mem_univ _, fun _ hi => if_pos hi⟩
  have deg : DegreeLE D H := degree_pin_div hq S x (q y)
  obtain ⟨w, hw, cost, cover⟩ := Direct.PolySign.gap_cover hD deg y (L := 1) (b := 1/2)
    zero_lt_one (by norm_num) bounded
  refine ⟨y, fixed, w, hw, cost.trans_eq (by ring), ?_⟩
  intro z hz near
  have drop : H y - H z < 1/2 := lt_of_not_ge fun h => (not_le_of_gt near) (cover z h)
  have keep : (1 : ℝ)/2 < H z := by linarith only [norm, drop]
  have big : T / 2 < |q z| := by
    have e := keep.trans_le (le_abs_self (H z))
    unfold H at e
    rw [pin_eq hz, abs_div] at e
    have a := (lt_div_iff₀ pos).mp e
    linarith only [large,a]
  apply le_of_mul_le_mul_right _ (show 0 < |q z| by linarith only [big,hT])
  rw [← abs_mul, mul_assoc, abs_mul, abs_of_pos hT]
  have bound := mul_le_mul_of_nonneg_left (hprod z) hT.le
  linarith only [bound,big]

end Direct.PolyFlip
