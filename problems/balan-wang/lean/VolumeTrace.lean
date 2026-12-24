import Moments

/-! The squared-volume ratio at ranks m-2 and m-1. -/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n} {i j : Fin n}


def axis (j : Fin m) : Vec m := fun k => if j = k then 1 else 0

@[simp] theorem axis_ip (j : Fin m) (x : Vec m) : ip (axis j) x = x j := by
  unfold ip axis
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · simp
  · intro k _ h
    rw [if_neg (Ne.symm h),zero_mul]

@[simp] theorem ip_axis (x : Vec m) (j : Fin m) : ip x (axis j) = x j := by
  rw [ip_comm,axis_ip]

theorem trace_product (x y : Vec m) : ∑ j, ip x (axis j) * ip y (axis j) = ip x y := by
  simp only [ip_axis]
  rfl

theorem Stable.line_inner (h : Stable a t) {k : ℕ} (hk : k+1 = m) (x y : Vec m) :
    ip (moment a k x) y =
      ∑ S ∈ level n k, wt a S * (ip x (normal a S) * ip (normal a S) y) := by
  rw [h.moment_line hk,sum_ip]
  exact sum_congr rfl (fun _ _ => by rw [smul_ip,mul_assoc])

theorem Stable.trace_line (h : Stable a t) {k : ℕ} (hk : k+1 = m) :
    (∑ j : Fin m, ip (moment a k (axis j)) (axis j)) = mass a k := by
  simp_rw [h.line_inner hk]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hs
  rw [← mul_sum]
  simp only [axis_ip,ip_axis]
  have e : sq (normal a S) = 1 :=
    (normal_ok a (show S.card < m by rw [in_level.mp hs]; omega)).2
  exact by change wt a S * sq (normal a S) = _; rw [e,mul_one]

theorem Stable.trace_plane (h : Stable a t) {k : ℕ} (hk : k+2 = m) :
    (∑ j : Fin m, ip (moment a k (axis j)) (axis j)) = mass a k * 2 := by
  simp only [moment,sum_ip,smul_ip,mass]
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro S hs
  obtain ⟨u,v,p⟩ := h.plane (show S.card + 2 = m by rw [in_level.mp hs,hk])
  rw [← mul_sum]
  simp only [p.decomp,add_ip,smul_ip,axis_ip,ip_axis,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib]
  change wt a S * (sq u + sq v) = _
  rw [p.unitL,p.unitR]
  ring

theorem Stable.trace_square (h : Stable a t) {k : ℕ} (hk : k+1 = m) :
    (∑ j : Fin m, ip (moment a k (moment a k (axis j))) (axis j)) =
      ∑ S ∈ level n k, wt a S * ip (normal a S) (moment a k (normal a S)) := by
  simp_rw [h.line_inner hk (moment a k _)]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← mul_sum]
  simp_rw [moment_symm a k (axis _),axis_ip,ip_axis]
  exact congrArg (fun x : ℝ => wt a S * x) (ip_comm (moment a k (normal a S)) (normal a S))

theorem Stable.trace_second (h : Stable a t) {k : ℕ} (hk : k+2 = m) :
    mass a (k+1)^2 -
      (∑ S ∈ level n (k+1), wt a S * ip (normal a S) (moment a (k+1) (normal a S))) =
      mass a m * (mass a k * 2) := by
  have g : k+1+1 = m := hk
  have e := sum_congr (s₁ := (univ : Finset (Fin m))) rfl (fun j _ =>
    congrArg (fun x => ip x (axis j)) (h.second hk (axis j)))
  simp only [sub_ip,smul_ip,sum_sub_distrib,← mul_sum,h.trace_plane hk,
    h.trace_line g,h.trace_square g] at e
  rw [pow_two]
  exact e

theorem Stable.trace_gram (h : Stable a t) {k : ℕ} (hk : k+1 = m) :
    (∑ S ∈ level n k, wt a S * ip (normal a S) (gram a (normal a S))) =
      (m : ℝ) * mass a m := by
  have e : (∑ j : Fin m, ip (moment a k (gram a (axis j))) (axis j)) = (m : ℝ) * mass a m := by
    simp only [h.adjugate hk,smul_ip,axis_ip,axis,if_true,mul_one,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
  rw [← e]
  simp_rw [h.line_inner hk]
  rw [sum_comm (s := (univ : Finset (Fin m)))]
  apply sum_congr rfl
  intro S _
  rw [← mul_sum]
  simp_rw [gram_symm a (axis _),axis_ip,ip_axis]
  exact congrArg (fun x : ℝ => wt a S * x) (ip_comm _ _)

theorem Stable.gram_energy (h : Stable a t) {k : ℕ} (hk : k+1 = m) :
    (∑ S ∈ level n k, wt a S * sq (gram a (normal a S))) =
      mass a m * ∑ i, sq (a i) := by
  have e (x : Vec m) : sq (gram a x) = ∑ i, ip x (a i) * ip (gram a (a i)) x := by
    calc
      _ = ip (∑ i, ip (a i) x • a i) (gram a x) := rfl
      _ = _ := by
        rw [sum_ip]
        apply sum_congr rfl
        intro i _
        rw [smul_ip,← gram_symm,ip_comm (a i) x]
  simp_rw [e,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sq,← smul_ip,← h.adjugate hk,h.line_inner hk]
  apply sum_congr rfl
  intro S _
  rw [mul_comm (ip (normal a S) (a i))]

end CriticalFrames.Geometry
end
