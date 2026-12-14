import Prophet58.MeshProduct
import Prophet58.MeshDiff

/-! The differentiated path bound. Carry a lower bound for the product
and a weighted sum of gains separately. -/

namespace Prophet58.Mesh
noncomputable section
open Real Set

def factorMass (n : ℕ) (i : ℕ) := 1-(i:ℝ)*size n

def benefit (n : ℕ) (a : ℝ) := 2*a*(1/((n:ℝ)*(n+1:ℝ)))

def credit (n : ℕ) (a : ℝ) (i : ℕ) :=
  benefit n a * ((i:ℝ)-1)*(2*n-i:ℝ)/(2*n:ℝ)

def tilt (a : ℝ) (n i : ℕ) (t : ℝ) := power (width n t) (path a n i t)

variable {n i : ℕ} {t a x s z d P : ℝ}

theorem fm_step (n i : ℕ) :
    factorMass n (i+1) = factorMass n i-size n := by
  rw [factorMass,factorMass,Nat.cast_succ]; ring

theorem fm_nonneg (h : 2 ≤ n) (hi : i ≤ n) : 0 ≤ factorMass n i := by
  have p : (0:ℝ) < n := by linarith only [cast_two h]
  have e : (i:ℝ) ≤ n := by exact_mod_cast hi
  rw [factorMass,size,← mul_div_assoc,mul_one,sub_nonneg,div_le_one p]
  exact e

theorem credit_step (h : 2 ≤ n) (a : ℝ) (i : ℕ) :
    credit n a (i+1) = credit n a i+factorMass n i*benefit n a := by
  have p : (0:ℝ) < n := by linarith only [cast_two h]
  rw [credit,credit,Nat.cast_succ,factorMass,size]
  field_simp
  ring

theorem width_deriv (n : ℕ) (t : ℝ) : HasDerivAt (width n) (-size n) t := by
  simpa [width,size,neg_div] using (((hasDerivAt_id' t).const_sub (1:ℝ)).div_const (n:ℝ))

theorem start_deriv (n : ℕ) (a t : ℝ) :
    HasDerivAt (path a n 0) (speed a 1) t := by
  have e : speed a 1 = -(1*(1+a)) := by rw [speed,log_one];ring
  rw [e]
  exact ((hasDerivAt_id' t).mul_const (1+a)).const_sub 1

theorem slope_at (h : 2 ≤ n) (ht : t ∈ Icc 0 (size (n+1)))
    (hd : HasDerivAt (path a n i) d t) (hx : 0 < path a n i t) :
    HasDerivAt (path a n (i+1))
      (multiplier (width n t) (path a n i t)*d + (-size n)*speed a (tilt a n i t)) t :=
  derivative a (width_deriv _ _) hd (width_lt h ht) hx

theorem start_credit (h : 2 ≤ n) (ht : t ∈ Icc 0 (size (n+1))) (ha : 0 < a)
    (hf : 0 ≤ path a n n t) :
    ∃ d, HasDerivAt (path a n 1) d t ∧
      factorMass n 1*speed a (tilt a n 0 t)+credit n a 1*1 ≤ d := by
  have p := path_pos h ht ha hf (by omega : 0 < n)
  have b := path_le h ht ha.le 0
  have q : path a n 0 t=(1-t)*(1:ℝ)-t*a := by rw [path];ring
  have hs := width_lt h ht
  have e := speed_gain ha.le ht.1 (width_bounds h ht).1 hs zero_lt_one le_rfl p b q
  have v : 0 ≤ multiplier (width n t) (path a n 0 t) * (2*a*t^2/(1-width n t)) :=
    mul_nonneg (rpow_nonneg p.le _) (div_nonneg (by positivity) (sub_nonneg.mpr hs.le))
  refine ⟨_,slope_at h ht (start_deriv n a t) p,?_⟩
  rw [credit,Nat.cast_one,sub_self,mul_zero,zero_mul,zero_div,zero_mul,add_zero,
    factorMass,Nat.cast_one,one_mul,tilt]
  linarith only [e,v]

theorem recurring (h : 2 ≤ n) (ht : t ∈ Icc 0 (size (n+1))) (ha : 0 < a)
    (hf : 0 ≤ path a n n t) (hi : i+1 < n) :
    multiplier (width n t) (path a n (i+1) t)*benefit n a ≤
      multiplier (width n t) (path a n (i+1) t)*speed a (tilt a n i t)
        -speed a (tilt a n (i+1) t) := by
  have hy := path_pos h ht ha hf hi
  have hp := path_pos h ht ha hf (show i < n by omega)
  have hz : 0 < tilt a n i t := rpow_pos_of_pos hp _
  have hu := width_lt h ht
  have c := power_le hu hp (path_le h ht ha.le i)
  have e : path a n (i+1) t = (1-width n t)*tilt a n i t-width n t*a := by
    rw [path,update_at hp.le]
    rfl
  refine le_trans ?_ (speed_gain ha.le (width_pos h ht).le le_rfl hu hz c hy
    (path_le h ht ha.le _) e)
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hy.le _)
  rw [benefit,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (width_square h ht) (by positivity)

theorem gain_step (h : 2 ≤ n) (hi : i < n) (ha : 0 < a) (hp : P ≤ 1)
    {D R S : ℝ} (hD : 0 ≤ D) (he : D*benefit n a ≤ D*R-S)
    (hd : factorMass n i*R+credit n a i*P ≤ d) :
    factorMass n (i+1)*S+credit n a (i+1)*(P*D) ≤ D*d+(-size n)*S := by
  have z := fm_nonneg h hi.le
  have v : 0 ≤ benefit n a := by unfold benefit;positivity
  have g := mul_le_of_le_one_right (mul_nonneg hD v) hp
  rw [credit_step h,fm_step]
  linarith only [mul_le_mul_of_nonneg_left hd hD,
    mul_le_mul_of_nonneg_left (g.trans he) z]

end
end Prophet58.Mesh
