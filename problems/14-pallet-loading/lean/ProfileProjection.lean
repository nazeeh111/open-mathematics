import ProfileMembership
import SampleExtend
import SampleOriginal

/-! The support formulation of the two rounded projections.
First identify a single upper-table condition with a height hull.
The slope at the vertical intercept supplies the missing axis. -/

namespace PalletLoading.Support.Sampling.Profile
open AxisChange Finset

variable {H u v k l c P R : ℕ}

/-- A table bound valid for all finite ratios controls the pure
vertical intercept as well. The finite ratio PH+1 already suffices. -/
theorem vertical_bound (hu : 0<u) (hv : 0<v) (f : Upper H u v l P c) :
    l≤P*(H/v) := by
  let z := P*H+1
  have line : FitsInto H u v (H+(H/v)*z) 1 z := by
    intro i j fit
    have hi := Nat.le_mul_of_pos_right i hu
    have hj := (Nat.le_div_iff_mul_le hv).mpr (show j*v≤H by omega)
    rw [mul_one]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hj)
  have high := f.integral (by decide) line
  apply le_of_not_gt
  intro bad
  have low := Nat.mul_le_mul_right z (show P*(H/v)+1≤l from bad)
  unfold z at high low
  linarith only [high,low,Nat.zero_le c]

theorem upper_to_hull (hu : 0<u) (hv : 0<v) (f : Upper H u v l P c) :
    Three.Hull H v u H P c l := by
  classical
  intro m n
  rcases eq_zero_or_pos m with zero|pos
  · refine ⟨(0,H/v),⟨Nat.zero_le _,by simpa using Nat.div_mul_le_self H v⟩,?_⟩
    dsimp only
    rw [zero,zero_mul,zero_mul,zero_add,zero_add]
    linarith only [Nat.mul_le_mul_left n (vertical_bound hu hv f)]
  let S := (range (H+1) ×ˢ range (H+1)).filter (Three.Valid H v u H)
  have ne : S.Nonempty := ⟨(0,0),by simp [S,Three.Valid]⟩
  obtain ⟨A,mem,best⟩ := exists_max_image S (fun A => m*A.1+n*A.2) ne
  have line : FitsInto H u v (m*A.1+n*A.2) m n := by
    intro i j fit
    have x : i≤H := (Nat.le_mul_of_pos_right i hu).trans (by omega)
    have y : j≤H := (Nat.le_mul_of_pos_right j hv).trans (by omega)
    rw [mul_comm i,mul_comm j]
    exact best (i,j) (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le x),mem_range.mpr (Nat.lt_succ_of_le y)⟩,
      ⟨x,fit⟩⟩)
  refine ⟨A,(mem_filter.mp mem).2,?_⟩
  rw [mul_comm m c,mul_comm n l]
  exact f.integral pos line

theorem hull_to_upper (hv : 0<v) (hp : 0<P) (h : Three.Hull H v u H P c l) :
    Upper H u v l P c := by
  obtain ⟨x,y,valid,hx,hy⟩ := (h.integral hv hp).expand
  intro w q t _ _ _ s
  have each (i : Fin P) : (x i:ℝ)+y i*w≤(q:ℝ)+t := s (x i) (y i) (valid i).2
  have total : (∑ i, ((x i:ℝ)+y i*w))≤∑ _ : Fin P, ((q:ℝ)+t) :=
    sum_le_sum fun i _ => each i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← sum_mul,
    ← Nat.cast_sum,← Nat.cast_sum,hx,hy] at total
  exact total

theorem upper_iff_hull (hu : 0<u) (hv : 0<v) (hp : 0<P) :
    Upper H u v l P c ↔ Three.Hull H v u H P c l :=
  ⟨upper_to_hull hu hv,hull_to_upper hv hp⟩

#print axioms vertical_bound
#print axioms upper_to_hull
#print axioms hull_to_upper
#print axioms upper_iff_hull
end PalletLoading.Support.Sampling.Profile
