import Prophet58.TwoMoment

/-! The stopped moment with three possible rejections. -/

namespace Prophet58.Third
noncomputable section
open Real

theorem threes (a b s : ℝ) (k : ℕ) :
    edge a b s k 3 = a^k * (exp (-s)^3+k*b*exp (-s)^2+
      k*(k+1:ℝ)/2*b^2*exp (-s)) := by
  induction k with
  | zero =>
    rw [edge]
    norm_num
    rw [show -(s*3) = -s + -s + -s by ring,exp_add,exp_add]
    ring
  | succ k ih =>
    rw [edge_step,ih,Second.twos,Nat.cast_succ,pow_succ]
    ring

theorem geom_three (q a b : ℝ) (k : ℕ) :
    (exp (-b)-a)^3*edge q a b 3 k =
      q^3*(exp (-b)^(k+3)-exp (-b)^3*a^k -
        k*exp (-b)^2*(exp (-b)-a)*a^k -
        k*(k+1:ℝ)/2*exp (-b)*(exp (-b)-a)^2*a^k) := by
  induction k with
  | zero => simp [edge]
  | succ k ih =>
    rw [edge_step]
    have h := Second.geom_two q a b (k+1)
    rw [Nat.cast_succ,pow_succ a k,pow_succ (exp (-b)) (k+3)]
    rw [Nat.cast_succ,show k+1+2=k+3 by rfl,pow_succ a (k+1),pow_succ a k] at h
    linear_combination a * ih + q * (exp (-b)-a) * h

def evalMoment (a z A : ℝ) (k : ℕ) :=
  a^k * (z^3+k*(1-a)*z^2+k*(k+1:ℝ)/2*(1-a)^2*z) +
    ((1-a)/(A-a))^3*(A^(k+3)-A^3*a^k-k*A^2*(A-a)*a^k-
      k*(k+1:ℝ)/2*A*(A-a)^2*a^k)

theorem form (k : ℕ) {a : ℝ} (ha : 0 < a) (hb : a < 1)
    (s u z A : ℝ) (hz : exp (-(a*s)) = z) (hu : a+(1-a)*exp (-u) = A) :
    stoppedMoment a s (forcePrice a u) k 3 = evalMoment a z A k := by
  have h : 0 < A-a := by
    rw [← hu,add_sub_cancel_left]; exact mul_pos (sub_pos.mpr hb) (exp_pos _)
  have e := geom_three (1-a) a (forcePrice a u) k
  rw [Second.discount ha hb,hu] at e
  rw [stoppedMoment,threes,hz,evalMoment,div_pow]
  congr 1
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (pow_pos h 3).ne').mpr
  rwa [mul_comm]

def obstacle (x u : ℝ) :=
    (1+3*x)^3/27+(1+3*x)^2/3+3*(1+x)*(1+3*x)/2+
    64*((1+3*x/4)^3*(u-1)-3/4*(1+3*x/4)^2-9/32*(1+x)*(1+3*x/4))

theorem factor {K : ℕ} {a x : ℝ} (hk : (K:ℝ)*x=1) (hb : a < 1)
    (hv : a*(1+3*x)=1) :
    evalMoment a (1/3) (a*(1+3*x/4)) K =
      a^(K+3)*obstacle x ((1+3*x/4)^K) := by
  let r := 1+3*x/4
  have u : 1-a=3*a*x := by linarith only [hv]
  have v : a*r-a=(1-a)/4 := by unfold r; rw [u]; ring
  have c : (1-a)/(a*r-a)=4 := by
    rw [div_eq_iff (by rw [v]; have h := sub_pos.mpr hb; positivity),v]
    ring
  have h : (K:ℝ)*(1-a)=3*a := by rw [u];linear_combination 3*a*hk
  have g : (K:ℝ)*(K+1:ℝ)*(1-a)^2 = 9*a^2*(1+x) := by
    rw [show (K:ℝ)*(K+1:ℝ)*(1-a)^2 = (K*(1-a))*(K*(1-a)+(1-a)) by ring,h,u]
    ring
  have b : 1+3*x = 1/a := by
    have s : a ≠ 0 := left_ne_zero_of_mul_eq_one hv
    rw [eq_div_iff s,mul_comm,hv]
  unfold evalMoment
  rw [c]
  have e : (K:ℝ)*(K+1:ℝ)/2*(1-a)^2 = 9*a^2*(1+x)/2 := by linarith only [g]
  have z : (K:ℝ)*(K+1:ℝ)/2*(a*r-a)^2 = 9*a^2*(1+x)/32 := by rw [v];linarith only [g]
  have y : (K:ℝ)*(a*r-a) = 3*a/4 := by rw [v];linarith only [h]
  have eq : (K:ℝ)*(K+1:ℝ)/2*(a*r)*(a*r-a)^2 =
      a*r*(9*a^2*(1+x)/32) := by rw [← z];ring
  have eq' : (K:ℝ)*(a*r)^2*(a*r-a)= (a*r)^2*(3*a/4) := by rw [← y];ring
  change _ + 4^3*((a*r)^(K+3)-(a*r)^3*a^K-K*(a*r)^2*(a*r-a)*a^K-
    K*(K+1:ℝ)/2*(a*r)*(a*r-a)^2*a^K) = _
  rw [eq,eq',mul_pow _ _ (K+3),pow_add a K 3,pow_add r K 3]
  rw [h,e,obstacle,b]
  have s : a ≠ 0 := left_ne_zero_of_mul_eq_one hv
  unfold r
  field_simp
  ring

end
end Prophet58.Third
