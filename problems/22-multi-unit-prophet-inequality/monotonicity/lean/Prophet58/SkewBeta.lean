import Prophet58.HeatBeta
import Mathlib.Tactic.LinearCombination

/-! Normalized central moments, with the scale of the pooled labels. -/
namespace Prophet58.Skew
noncomputable section
open Heat
variable {k m : ℕ} {N a h s : ℝ}

def moment (k m : ℕ) (a s N : ℝ) (i : ℕ) :=
  central k m a i / (N*s^i)

theorem recurrence (hN : N=(k:ℝ)+m+3) (hk : N*a=k+1)
    (hs : 0 < s) (hn : N*s*h=1) (he : N*s^2=a*(1-a)) (i : ℕ) :
    (1+((i:ℝ)+1)*(1/N))*moment k m a s N (i+2) =
      (i+1:ℝ)*(moment k m a s N i+(1-2*a)*h*moment k m a s N (i+1)) := by
  have np : 0 < N := by rw [hN];positivity
  have v := central_step hN hk i
  have eq (n : ℕ) : central k m a n = moment k m a s N n*(N*s^n) := by
    rw [moment,div_mul_cancel₀ _ (by positivity)]
  rw [eq (i+2),eq (i+1),eq i,pow_add s i 2,pow_add s i 1,pow_one,← he] at v
  have z : h*N*s=1 := by linarith only [hn]
  apply mul_left_cancel₀ (show (N*s^i)*(N*s^2) ≠ 0 by positivity)
  have d : (N*s^i)*(N*s^2)*(1+(i+1:ℝ)*(1/N)) =
      (N+(i+1:ℝ))*(N*(s^i*s^2)) := by field_simp;ring
  rw [← mul_assoc,d]
  linear_combination v-(i+1:ℝ)*(1-2*a)*moment k m a s N (i+1)*(N*s^i*s)*z

def poly (x : ℝ) := x^3+3/2*x^2-2*x-1

theorem sixth (x : ℝ) : 1800*max 0 (x-12/5) ≤ poly x^2 := by
  rcases le_total (x-12/5) 0 with h|h
  · rw [max_eq_left h,mul_zero]
    exact sq_nonneg _
  rw [max_eq_right h]
  have d : 3193/100*(x-12/5)+14239/1000 ≤ poly x := by
    unfold poly
    linarith only [mul_nonneg (sq_nonneg (x-29/10))
      (show 0 ≤ x+73/10 by linarith only [h])]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) d 2)
  linarith only [sq_nonneg (3193/100*(x-12/5)-14239/1000),h]

theorem raw {w t u v x y z : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/2500))
    (hw : |w| ≤ 1/25)
    (u₂ : (1+t)*u=1)
    (u₃ : (1+2*t)*v=2*(w*u))
    (u₄ : (1+3*t)*x=3*(u+w*v))
    (u₅ : (1+4*t)*y=4*(v+w*x))
    (u₆ : (1+5*t)*z=5*(x+w*y)) :
    z+3*y-7/4*x-8*v+u+1 ≤ 153/10 := by
  have a := ht.1
  have r (i m b : ℝ) (hi : 0 ≤ i)
      (h : |(1+i*t)*m| ≤ b) : |m| ≤ b := by
    have p : 1 ≤ 1+i*t := le_add_of_nonneg_right (mul_nonneg hi a)
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans p)] at h
    exact (le_mul_of_one_le_left (abs_nonneg _) p).trans h
  have a₁ : 0 < 1+t := by positivity
  have p : 999/1000 ≤ u := by
    apply le_of_mul_le_mul_left _ a₁
    linarith only [u₂,ht.2]
  have q : |u| ≤ 1 := by
    apply r 1 u 1 (by norm_num)
    rw [one_mul,u₂,abs_one]
  have j : |v| ≤ 8/100 := by
    apply r 2 v _ (by norm_num)
    rw [u₃,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul hw q (abs_nonneg _) (by norm_num)]
  have f : |w*v| ≤ 32/10000 := by
    rw [abs_mul]
    linarith only [mul_le_mul hw j (abs_nonneg _) (by norm_num)]
  have k₀ : 297/100 ≤ x := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+3*t by positivity)
    linarith only [u₄,p,(abs_le.mp f).1,ht.2]
  have k₁ : |x| ≤ 301/100 := by
    apply r 3 x _ (by norm_num)
    rw [u₄,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [abs_add_le u (w*v),f,q]
  have l : |y| ≤ 802/1000 := by
    apply r 4 y _ (by norm_num)
    rw [u₅,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    have e : |w*x| ≤ 1/25*(301/100) := by
      rw [abs_mul]
      exact mul_le_mul hw k₁ (abs_nonneg _) (by norm_num)
    linarith only [j,e,abs_add_le v (w*x)]
  have n : |z| ≤ 15211/1000 := by
    apply r 5 z _ (by norm_num)
    rw [u₆,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5)]
    have e : |w*y| ≤ 1/25*(802/1000) := by
      rw [abs_mul]
      exact mul_le_mul hw l (abs_nonneg _) (by norm_num)
    linarith only [k₁,e,abs_add_le x (w*y)]
  linarith only [(abs_le.mp q).2,(abs_le.mp j).1,k₀,(abs_le.mp l).2,(abs_le.mp n).2]

end
end Prophet58.Skew
