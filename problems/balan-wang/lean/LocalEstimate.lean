import FarPairs
import Diagonal

/-! Upper and lower estimates in one two-dimensional quotient. -/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n} {i j : Fin n}
variable {H : Sites n} {u v : Vec m}

def total (a : ArrayR n m) (S : Sites n) : ℝ :=
  ∑ i ∈ S, weight a S i ^ 2

theorem three_terms {w x y z : ℝ} (hp : 0 ≤ w) (hb : w ≤ 3*|x| + 2*y + 4*z) :
    w^2 ≤ 36*x^2 + 16*y^2 + 64*z^2 := by
  have he := pow_le_pow_left₀ hp hb 2
  rw [← sq_abs x]
  linarith only [he,sq_nonneg (3*|x| - 2*y),sq_nonneg (3*|x| - 4*z),sq_nonneg (2*y-4*z),
    sq_nonneg |x|,sq_nonneg y,sq_nonneg z]

theorem Stable.total_bound (h : Stable a t) (hc : H.card + 2 = m)
    (b : Plane a H u v) (hi : i ∈ windowSet a H u v 1) :
    total a (insert i H) ≤
      100000 * t⁻¹ + 16 * ∑ k ∈ H, variation a H u v i k ^ 2 := by
  obtain ⟨z,hz,e⟩ := h.envelope hc b ⟨i,hi⟩
  have hn := (window_ok hi).1
  have he : (insert i H).card + 1 = m := by rw [card_insert_of_not_mem hn]; omega
  have l (k) (hk : k ∈ H) := three_terms
    (h.weight_bounds he (mem_insert_of_mem hk)).1 (e _ hi k hk)
  have hb := sum_le_sum l
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hb
  unfold total
  rw [sum_insert hn]
  have hu := h.height_size hc b (by norm_num : (1:ℝ) ≤ 2) hi
  have hd := (h.weight_bounds he (mem_insert_self i _)).2
  linarith only [hz,hu,hb,hd,inv_nonneg.mpr h.pos.le]

theorem Stable.lift (h : Stable a t) (hc : H.card + 2 = m) (b : Plane a H u v) :
    (∑ i ∈ windowSet a H u v 1, distance a H u v i * total a (insert i H)) ≤
      1000000 * t⁻¹ := by
  let G := windowSet a H u v 1
  let T := windowSet a H u v 2
  let d := distance a H u v
  let V (i) := ∑ k ∈ H, variation a H u v i k ^ 2
  have hgt : G ⊆ T := window_sub _ _ _ _ (by norm_num)
  obtain ⟨w,y⟩ := h.chart hc b (le_refl (2:ℝ))
  have hp : 0 ≤ t⁻¹ := inv_nonneg.mpr h.pos.le
  have hd (i) (hi : i ∈ T) : 0 ≤ d i := (Line.space_spec w hi).1.le
  have hs : ∑ i ∈ G, d i ≤ 5 :=
    (sum_le_sum_of_subset_of_nonneg hgt (fun i hi _ => hd i hi)).trans (Line.space_sum w)
  have hv : (∑ i ∈ G, d i * V i) ≤ 32*t⁻¹ :=
    (sum_le_sum_of_subset_of_nonneg hgt (fun i hi _ =>
      mul_nonneg (hd _ hi) (sum_nonneg (fun _ _ => sq_nonneg _)))).trans
      (Line.near_energy w hp y)
  have he : (∑ i ∈ G, d i * total a (insert i H)) ≤
      ∑ i ∈ G, (d i * (100000 * t⁻¹) + 16 * (d i * V i)) := by
    apply sum_le_sum
    intro i hi
    refine (mul_le_mul_of_nonneg_left (h.total_bound hc b hi) (hd i (hgt hi))).trans (le_of_eq ?_)
    unfold V
    ring
  rw [sum_add_distrib,← sum_mul,← mul_sum] at he
  have hmul := mul_le_mul_of_nonneg_right hs hp
  change (∑ i ∈ G, d i * total a (insert i H)) ≤ _
  linarith only [hv,he,hmul,hp]

theorem Stable.packing (h : Stable a t) (hc : H.card + 2 = m) (b : Plane a H u v)
    {N : ℝ} (hn : 40 ≤ N) (hs : N ≤ 2 * (windowSet a H u v 1).card) :
    N * √N / 40 ≤ ∑ i ∈ windowSet a H u v 1, √(distance a H u v i) *
      (√(sq (pr a H (a i))) * weight a (insert i H) i) := by
  refine Line.angular (h.chart hc b (le_refl (2:ℝ))).1
    (window_sub _ _ _ _ (by norm_num : (1:ℝ) ≤ 2)) hn hs _ ?_ ?_
  · intro i hi
    have he : (insert i H).card + 1 = m := by
      rw [card_insert_of_not_mem (window_ok hi).1]; omega
    exact mul_nonneg (Real.sqrt_nonneg _) (h.weight_bounds he (mem_insert_self _ _)).1
  · exact fun _ hi => h.close_weight hc b hi

end CriticalFrames.Geometry
end
