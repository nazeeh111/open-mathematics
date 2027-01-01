import ProjectionBase

/-! Finite inequalities in the lattice argument for integer minors.
This file does not assume any statement about sphere packing density. -/
namespace CriticalFrames.Geometry.MinorHeight
noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] {m : ℕ}

theorem gap_cost (w g s n : ℝ) (hw : 0 < w) (h : 1 ≤ s*w*g) :
    4*n ≤ n^2*w + 4*s*g := by
  apply le_of_mul_le_mul_right _ hw
  nlinarith only [sq_nonneg (n*w-2),h]

theorem radial_sum (r : ι → ℝ) (v : Equiv.Perm ι) (h : ∑ i,(r i)^2 = 2) :
    ∑ i, r i*r (v i) ≤ 2 := by
  have t := sum_le_sum (s:=univ) (f:=fun i => 2*(r i*r (v i)))
    (g:=fun i => (r i)^2+(r (v i))^2)
    (fun i _ => by dsimp only; nlinarith only [sq_nonneg (r i-r (v i))])
  have e : (∑ i,(r (v i))^2) = 2 := (Equiv.sum_comp v (fun i => r i ^ 2)).trans h
  rw [←mul_sum,sum_add_distrib,h,e] at t
  linarith only [t]

/-- From the cyclic angle gaps and integral determinants to a lower
bound for the product of the two shortest independent vector lengths. -/
theorem first_two (r g : ι → ℝ) (v : Equiv.Perm ι) (s : ℝ)
    (hr : ∀ i, 0 < r i) (h : ∑ i,(r i)^2 = 2)
    (hb : ∀ i, 1 ≤ s*(r i*r (v i))*g i) :
    (Fintype.card ι:ℝ)^2 ≤ 2*s*∑ i,g i := by
  let n := (Fintype.card ι:ℝ)
  have t := sum_le_sum (s:=univ) (fun i _ =>
    gap_cost _ _ s n (mul_pos (hr i) (hr (v i))) (hb i))
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,←mul_sum,←mul_sum] at t
  have e := mul_le_mul_of_nonneg_left (radial_sum r v h) (sq_nonneg n)
  unfold n at t e
  nlinarith only [t,e]

theorem zero_labels (R z n a : ℝ) (hR : 0 ≤ R) (hz : 0 ≤ z) (h : 2*R ≤ n)
    (hs : z < R) (ha : (n-z)^2 ≤ (R-z)*a) : n^2 ≤ R*a := by
  have x := mul_nonneg hz (add_nonneg
    (mul_nonneg (show 0 ≤ n by linarith) (sub_nonneg.mpr h)) (mul_nonneg hR hz))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hs)
  nlinarith only [x,mul_le_mul_of_nonneg_left ha hR]

theorem double_distance (x : ι → Vec m) :
    (∑ i,∑ j,sq (x i-x j)) =
      2*(Fintype.card ι:ℝ)*(∑ i,sq (x i)) - 2*sq (∑ i,x i) := by
  have e (u v : Vec m) : sq (u-v)=sq u+sq v-2*ip u v := by
    rw [sq,sub_ip,ip_sub,ip_sub,ip_comm v u]
    unfold sq
    ring
  simp only [e,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  have h : sq (∑ i,x i) = ∑ i,∑ j,ip (x i) (x j) := by
    rw [sq,sum_ip]
    simp only [ip_sum]
  rw [h]
  ring

theorem separated (x : ι → Vec m)
    (h : ∀ i j, i ≠ j → 1 ≤ sq (x i-x j)) :
    (Fintype.card ι:ℝ)*((Fintype.card ι:ℝ)-1) ≤ ∑ i,∑ j,sq (x i-x j) := by
  classical
  have t (i : ι) :
      (Fintype.card ι:ℝ)-1 ≤ ∑ j,sq (x i-x j) := by
    calc
      _ = ∑ j : ι, ((1:ℝ) - if i=j then 1 else 0) := by
        simp
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        by_cases ij : i=j
        · simpa only [if_pos ij,sub_self] using sq_ge (x i-x j)
        · simpa only [if_neg ij,sub_zero] using h i j ij
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _ => t i)

/-- Blichfeldt's sum on the points where the gauge is positive, for
separation one. The argument also applies to the empty set. -/
theorem gauge (x : ι → Vec m) (h : ∀ i j, i ≠ j → 1 ≤ sq (x i-x j)) :
    (∑ i, (1-2*sq (x i))) ≤ 1 := by
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,←mul_sum]
  rcases isEmpty_or_nonempty ι with he|he
  · simp
  have k := separated x h
  rw [double_distance] at k
  have p : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ p
  nlinarith only [k,sq_ge (∑ i,x i)]

/-- Induction step for the elementary volume factor after increasing
the rank by two. The comparison is in squared form. -/
theorem volume_step (r a b v : ℝ) (hr : 0 ≤ r)
    (h : v ≤ 2*r*a^2) (hg : (r+2)*b=4*(r+1)*a) :
    16*v ≤ 2*(r+2)*b^2 := by
  apply le_of_mul_le_mul_left _ (show 0<r+2 by linarith)
  have f := congrArg (fun t : ℝ => t^2) hg
  dsimp only at f
  have t := mul_le_mul_of_nonneg_left h (show 0≤r+2 by linarith)
  nlinarith only [t,f,sq_nonneg a]

theorem support_cost (n r L : ℝ) (hr : 0<r) (hl : 0 ≤ L)
    (h : n^2 ≤ 2*(r-1)*L) : n^2/(2*r) ≤ L := by
  apply (div_le_iff₀ (by linarith)).mpr
  nlinarith only [h,hl]

end
end CriticalFrames.Geometry.MinorHeight
#print axioms CriticalFrames.Geometry.MinorHeight.gap_cost
#print axioms CriticalFrames.Geometry.MinorHeight.radial_sum
#print axioms CriticalFrames.Geometry.MinorHeight.first_two
#print axioms CriticalFrames.Geometry.MinorHeight.zero_labels
#print axioms CriticalFrames.Geometry.MinorHeight.double_distance
#print axioms CriticalFrames.Geometry.MinorHeight.separated
#print axioms CriticalFrames.Geometry.MinorHeight.gauge
#print axioms CriticalFrames.Geometry.MinorHeight.volume_step
#print axioms CriticalFrames.Geometry.MinorHeight.support_cost
