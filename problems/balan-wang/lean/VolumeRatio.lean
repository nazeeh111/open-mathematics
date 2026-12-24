import VolumeTrace

/-!
A coordinate proof of the volume bound. We compare the last two levels
of nontrivial projections with the Gram operator. This avoids a choice
of eigenvectors and gives the factor (m-1)^2 for the transfer argument.
-/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n} {i j : Fin n}


theorem wCauchy {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (x y : ι → Vec m) :
    (∑ i ∈ s, w i * ip (x i) (y i)) ^ 2 ≤
      (∑ i ∈ s, w i * sq (x i)) * (∑ i ∈ s, w i * sq (y i)) := by
  let u (f : ι → Vec m) := fun z : ι × Fin m => √(w z.1) * f z.1 z.2
  have e (f g : ι → Vec m) :
      (∑ z ∈ s ×ˢ univ, u f z * u g z) = ∑ i ∈ s, w i * ip (f i) (g i) := by
    rw [sum_product]
    refine sum_congr rfl ?_
    intro i hi
    simp only [ip,mul_sum,u]
    refine sum_congr rfl ?_
    intro j _
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (hw i hi)]
  have hc := sum_mul_sq_le_sq_mul_sq (s ×ˢ univ) (u x) (u y)
  simp only [e,pow_two] at hc
  rw [pow_two]
  exact hc

theorem Stable.trace_cross (h : Stable a t) {k : ℕ} (hk : k+1 = m)
    {x : Vec m} (hx : sq x = 1) :
    (∑ S ∈ level n k, wt a S *
      ip (normal a S - ip x (normal a S) • x) (gram a (normal a S))) =
        ((m : ℝ)-1) * mass a m := by
  simp only [sub_ip,smul_ip,mul_sub,sum_sub_distrib]
  rw [h.trace_gram hk]
  have e : ∑ S ∈ level n k, wt a S *
      (ip x (normal a S) * ip x (gram a (normal a S))) = mass a m := by
    rw [← mul_one (mass a m),← hx]
    change _ = mass a m * ip x x
    rw [← ip_smul,← h.adjugate' hk,← gram_symm,← moment_symm,h.line_inner hk]
    apply sum_congr rfl
    intro S _
    rw [gram_symm,ip_comm (normal a S) x]
    ring
  rw [e]
  ring

theorem Stable.trace_loss (h : Stable a t) {k : ℕ} (hk : k+1 = m)
    {x : Vec m} (hx : sq x = 1) :
    (∑ S ∈ level n k, wt a S *
      sq (normal a S - ip x (normal a S) • x)) = mass a k - ip x (moment a k x) := by
  rw [ip_comm x,h.line_inner hk]
  unfold mass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro S hs
  have v := (normal_ok a (show S.card < m by rw [in_level.mp hs]; omega)).2
  unfold sq at hx v ⊢
  simp only [sub_ip,ip_sub,smul_ip,ip_smul,hx,v,ip_comm (normal a S) x]
  ring

theorem Stable.one_loss (h : Stable a t) {k : ℕ} (hk : k+1 = m)
    {x : Vec m} (hx : sq x = 1) :
    ((m : ℝ)-1)^2 * mass a m ≤
      (mass a k - ip x (moment a k x)) * ∑ i, sq (a i) := by
  have b := wCauchy (level n k) (wt a)
    (fun _ hs => (h.weight_pos ((in_level.mp hs).trans_le (show k ≤ m by omega))).le)
    (fun S => normal a S - ip x (normal a S) • x)
    (fun S => gram a (normal a S))
  rw [h.trace_cross hk hx,h.trace_loss hk hx,h.gram_energy hk] at b
  apply le_of_mul_le_mul_right _ (h.mass_pos (le_refl m))
  linarith only [b]

theorem Stable.ratio (h : Stable a t) {k : ℕ} (hk : k+2 = m) :
    ((m : ℝ)-1)^2 * mass a (k+1) ≤
      (2 * ∑ i, sq (a i)) * mass a k := by
  have g : k+1+1 = m := hk
  have e := sum_le_sum (s := level n (k+1)) (fun S hs =>
    mul_le_mul_of_nonneg_left
      (h.one_loss g (normal_ok a (show S.card < m by rw [in_level.mp hs]; omega)).2)
      (h.weight_pos ((in_level.mp hs).trans_le (show k+1 ≤ m by omega))).le)
  simp only [← mul_assoc (wt a _) (_ - _) (∑ i, sq (a i)),← sum_mul,
    mul_sub (wt a _),sum_sub_distrib] at e
  have eq : (∑ S ∈ level n (k+1), wt a S) * mass a (k+1) -
     (∑ S ∈ level n (k+1), wt a S * ip (normal a S) (moment a (k+1) (normal a S))) =
      mass a m * (mass a k * 2) := by
    rw [show (∑ S ∈ level n (k+1), wt a S) = mass a (k+1) from rfl,← pow_two]
    exact h.trace_second hk
  rw [eq] at e
  apply le_of_mul_le_mul_right _ (h.mass_pos (le_refl m))
  change mass a (k+1) * _ ≤ _ at e
  linarith only [e]

end CriticalFrames.Geometry
end
