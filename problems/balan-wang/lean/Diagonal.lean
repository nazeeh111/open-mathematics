import CoordinateWeight

/-! The inverse coordinate across the closest pair of slopes. -/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n} {i j : Fin n}
variable {H : Sites n} {u v : Vec m}


theorem Plane.norm_id (b : Plane a H u v) {x : Vec m} (hx : Null a H x)
    (he : sq x = 1) (hix : ip (a i) x = 0) (hu : ip (a i) u ≠ 0) :
    ip x u = -(ip x v) * slope a u v i ∧
      √(sq (pr a H (a i))) * |ip x v| = |ip (a i) u| := by
  have e := b.decomp x
  rw [pr_fix hx] at e
  have d := hix
  conv_lhs at d => rw [e]
  rw [ip_add,ip_smul,ip_smul] at d
  have w : ip x u = -(ip x v) * slope a u v i := by
    apply mul_right_cancel₀ hu
    rw [mul_assoc,slope,div_mul_cancel₀ _ hu]
    linarith only [d]
  have norm : ip x u ^ 2 + ip x v ^ 2 = 1 := by
    rw [← b.sq_pr,pr_fix hx,he]
  rw [w] at norm
  refine ⟨w,?_⟩
  have eq : (√(sq (pr a H (a i))) * |ip x v|)^2 = |ip (a i) u|^2 := by
    rw [mul_pow,Real.sq_sqrt (sq_ge _),sq_abs,sq_abs,b.sq_split hu]
    calc
      _ = ip (a i) u ^ 2 * ((-ip x v * slope a u v i)^2 + ip x v ^ 2) := by ring
      _ = _ := by rw [norm,mul_one]
  have hp := mul_nonneg (Real.sqrt_nonneg (sq (pr a H (a i)))) (abs_nonneg (ip x v))
  exact le_antisymm
    ((le_abs_self _).trans (abs_le_of_sq_le_sq eq.le (abs_nonneg _)))
    ((le_abs_self _).trans (abs_le_of_sq_le_sq eq.ge hp))

theorem Stable.diagonal (h : Stable a t) (hc : H.card + 2 = m)
    (b : Plane a H u v) (hi : i ∈ windowSet a H u v 1)
    (hj : j ∈ windowSet a H u v 2) (hn : i ≠ j)
    {x : Vec m} (hx : Null a (insert i H) x) (he : sq x = 1) :
    √(sq (pr a H (a i))) *
      |ip (dual a (block H i j) i) x| * |slope a u v j - slope a u v i| =
      |1 + slope a u v i * slope a u v j| := by
  have p : Pair H i j := ⟨(window_ok hi).1,(window_ok hj).1,hn⟩
  have xx : Null a H x := fun k hk => hx k (mem_insert_of_mem hk)
  have hu := h.window_nonzero hc b hi
  have hv := h.window_nonzero hc b hj
  obtain ⟨e,r⟩ := b.norm_id xx he (hx _ (mem_insert_self _ _)) hu
  obtain ⟨c,d,hc',e1,e2,_⟩ := h.solve_pair hc p b xx hu hv
  have eq : c * (slope a u v j - slope a u v i) =
      -(ip x v) * (1 + slope a u v i * slope a u v j) := by
    rw [e] at e1
    linarith only [e2,congrArg (fun z => z * slope a u v j) e1]
  have hab := congrArg abs eq
  simp only [hc',abs_mul,abs_neg] at hab
  apply mul_right_cancel₀ (abs_pos.mpr hu).ne'
  calc
    _ = √(sq (pr a H (a i))) * ((|ip (dual a (block H i j) i) x| * |ip (a i) u|) *
         |slope a u v j - slope a u v i|) := by ring
    _ = _ := by rw [hab,← mul_assoc,r,mul_comm]

def distance (a : ArrayR n m) (H : Sites n) (u v : Vec m) :=
  Line.space (windowSet a H u v 2) (slope a u v)

theorem Stable.close_weight (h : Stable a t) (hc : H.card + 2 = m)
    (b : Plane a H u v) (hi : i ∈ windowSet a H u v 1)
    (small : distance a H u v i < 1/2) :
    1 ≤ 2 * distance a H u v i *
      (√(sq (pr a H (a i))) * weight a (insert i H) i) := by
  have hi' := window_sub a H u v (by norm_num : (1:ℝ) ≤ 2) hi
  have hh := Line.space_spec (h.chart hc b (le_refl (2:ℝ))).1 hi'
  obtain ⟨j,hj,hn,e⟩ := hh.2.2.2 small
  have ne := (window_ok hi).1
  obtain ⟨hx,he⟩ := normal_ok a (show (insert i H).card < m by
    rw [card_insert_of_not_mem ne]; omega)
  have hdiag := h.diagonal hc b hi hj hn hx he
  change distance a H u v i = _ at e
  rw [← e] at hdiag
  have low : 1/2 ≤ |1 + slope a u v i * slope a u v j| := by
    have ex : |slope a u v i * (slope a u v j - slope a u v i)| ≤ 1/2 := by
      rw [abs_mul,← e]
      exact (mul_le_of_le_one_left hh.1.le (h.window_bound hc b hi)).trans small.le
    linarith only [(abs_le.mp ex).1,sq_nonneg (slope a u v i),
      le_abs_self (1 + slope a u v i * slope a u v j)]
  obtain ⟨_,_,_,hmax⟩ := h.at_pair hc ne i
  have eq := hmax j ⟨ne,(window_ok hj).1,hn⟩
  have hsum := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left eq (Real.sqrt_nonneg (sq (pr a H (a i))))) hh.1.le
  unfold distance at *
  linarith only [low,hdiag,hsum]

end CriticalFrames.Geometry
end
