import CoordinateWeight

/-! A single envelope controls all the rows outside the larger chart. -/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n} {i j : Fin n}
variable {H : Sites n} {u v : Vec m}


theorem Stable.far_pair (h : Stable a t) (hc : H.card + 2 = m)
    (b : Plane a H u v) (hi : i ∈ windowSet a H u v 1)
    (hj : j ∈ windowSet a H v u (1/2)) (hn : i ≠ j)
    {x : Vec m} (hx : Null a H x) (he : sq x = 1) {k : Fin n} (hk : k ∈ H) :
    |ip (dual a (block H i j) k) x| ≤ 3*|height a H u i k| +
       4 * |height a H v j k| := by
  have p : Pair H i j := ⟨(window_ok hi).1,(window_ok hj).1,hn⟩
  obtain ⟨c,d,e1,e2,e3⟩ := h.solve_mixed hc p b hx
    (h.window_nonzero hc b hi) (h.window_nonzero hc b.swap hj)
  have cd : |c| ≤ 1 + |d| * (1/2) := by
    have e : c = ip x u - d*slope a v u j := by linarith only [e1]
    conv_lhs => rw [e]
    refine (abs_sub _ _).trans (add_le_add (unit_ip he b.unitL) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.window_bound hc b.swap hj) (abs_nonneg _)
  have dc : |d| ≤ 1 + |c| * 1 := by
    have e : d = ip x v - c*slope a u v i := by linarith only [e2]
    conv_lhs => rw [e]
    refine (abs_sub _ _).trans (add_le_add (unit_ip he b.unitR) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.window_bound hc b hi) (abs_nonneg _)
  rw [e3 k hk]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [cd,dc]) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [cd,dc]) (abs_nonneg _)

def variation (a : ArrayR n m) (H : Sites n) (u v : Vec m) :=
  Line.dev (windowSet a H u v 2) (slope a u v) (height a H u)

theorem Stable.envelope (h : Stable a t) (hc : H.card + 2 = m)
    (b : Plane a H u v) (hne : (windowSet a H u v 1).Nonempty) :
    ∃ z : Fin n → ℝ, (∑ k ∈ H, z k ^ 2) ≤ 1440 * t⁻¹ ∧
      ∀ i ∈ windowSet a H u v 1, ∀ k ∈ H,
        weight a (insert i H) k ≤ 3*|height a H u i k| +
          2*variation a H u v i k + 4*z k := by
  obtain ⟨r,hr⟩ := hne
  let F := windowSet a H v u (1/2)
  have hout : r ∉ F := by
    intro e
    have hn := abs_pos.mpr (h.window_nonzero hc b hr)
    change r ∈ windowSet a H v u (1/2) at e
    linarith only [hn,(window_ok hr).2,(window_ok e).2]
  have le2 : (1:ℝ)/2 ≤ 2 := by norm_num
  obtain ⟨hs,hf⟩ := h.chart hc b.swap le2
  obtain ⟨z,hz,hen,hsq⟩ := Line.far_energy hs (inv_nonneg.mpr h.pos.le) hf
    (fun j hj => (h.window_bound hc b.swap hj).trans (by norm_num))
    (fun _ hj => h.height_size hc b.swap le2 hj) hout
  refine ⟨z,hsq,?_⟩
  intro i hi k hk
  have hi' := window_sub a H u v (by norm_num : (1:ℝ) ≤ 2) hi
  have hp : 0 ≤ variation a H u v i k := Line.dev_nn _ _ hi' k
  obtain ⟨j,p,e,_⟩ := h.at_pair hc (window_ok hi).1 k
  have hJ : (insert i H).card < m := by rw [card_insert_of_not_mem p.left]; omega
  obtain ⟨hw,hw'⟩ := normal_ok a hJ
  have hH : Null a H (normal a (insert i H)) := fun l hl => hw _ (mem_insert_of_mem hl)
  rw [e]
  by_cases hj : j ∈ windowSet a H u v 2
  · have q := h.near_pair hc b hi hj p.ne hH hw' hk
    unfold variation
    linarith only [q,hz k,abs_nonneg (height a H u i k)]
  · have hgt : 2 * |ip (a j) u| < |ip (a j) v| := by
      exact lt_of_not_ge (fun e => hj (mem_filter.mpr ⟨mem_compl.mpr p.right,e⟩))
    have hx : j ∈ F := mem_filter.mpr ⟨mem_compl.mpr p.right,by linarith only [hgt]⟩
    have q := h.far_pair hc b hi hx p.ne hH hw' hk
    linarith only [q,hen j hx k,hp]

end CriticalFrames.Geometry
end
