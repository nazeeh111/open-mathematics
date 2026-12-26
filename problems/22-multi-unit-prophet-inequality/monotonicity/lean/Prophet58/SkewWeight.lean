import Prophet58.SkewBeta

/-! Integrate the sixth-degree polynomial after applying Jensen to a
convex hinge. The polynomial itself need not be convex. -/
namespace Prophet58.Skew
noncomputable section
open Threshold Heat
variable {k m : ℕ} {a N s h : ℝ}

def basis (a s : ℝ) (i : ℕ) (x : ℝ) := ((x-a)/s)^i
def weight (a s x : ℝ) := poly ((x-a)/s)^2

theorem mono_moment (hN : 0 < N) (i : ℕ) (a s : ℝ) :
    supply k (m+1) (basis a s i) = N*moment k m a s N i := by
  have e : basis a s i = (1/s^i) • (fun x : ℝ => (x-a)^i) := by
    ext x
    simp only [basis,Pi.smul_apply,smul_eq_mul,div_pow]
    ring
  rw [e,supply_mul,supplied,moment,div_eq_mul_inv _ (N*s^i),mul_inv_rev]
  unfold central
  calc
    _ = aggregate k m (fun x => (x-a)^i)*(s^i)⁻¹*(N*N⁻¹) := by rw [mul_inv_cancel₀ hN.ne']; ring
    _ = _ := by ring

theorem price_eq (hN : 0 < N) (a s : ℝ) :
    aggregate k m (weight a s) =
      let u := moment k m a s N
      N*(u 6+3*u 5-7/4*u 4-8*u 3+u 2+4*u 1+u 0) := by
  let b := basis a s
  have e : weight a s = b 6 + (3:ℝ) • b 5 + (-7/4:ℝ) • b 4 +
      (-8:ℝ) • b 3 + b 2 + (4:ℝ) • b 1 + b 0 := by
    ext x
    simp only [weight,poly,b,basis,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have t (i : ℕ) : Continuous (b i) := by unfold b basis;fun_prop
  rw [e,← supplied]
  have h₀ := t 6
  have b₅ : Continuous ((3:ℝ) • b 5) := (t 5).const_smul (3:ℝ)
  have b₄ : Continuous ((-7/4:ℝ) • b 4) := (t 4).const_smul (-7/4:ℝ)
  have b₃ : Continuous ((-8:ℝ) • b 3) := (t 3).const_smul (-8:ℝ)
  have b₁ : Continuous ((4:ℝ) • b 1) := (t 1).const_smul (4:ℝ)
  have h₁ : Continuous (b 6 + (3:ℝ) • b 5) := h₀.add b₅
  have h₂ : Continuous (b 6 + (3:ℝ) • b 5 + (-7/4:ℝ) • b 4) := h₁.add b₄
  have h₃ : Continuous (b 6 + (3:ℝ) • b 5 + (-7/4:ℝ) • b 4 + (-8:ℝ) • b 3) := h₂.add b₃
  have h₄ : Continuous (b 6 + (3:ℝ) • b 5 + (-7/4:ℝ) • b 4 + (-8:ℝ) • b 3 + b 2) := h₃.add (t 2)
  have h₅ : Continuous (b 6 + (3:ℝ) • b 5 + (-7/4:ℝ) • b 4 + (-8:ℝ) • b 3 + b 2 + (4:ℝ) • b 1) := h₄.add b₁
  rw [supply_add _ _ h₅ (t 0),supply_add _ _ h₄ b₁,supply_add _ _ h₃ (t 2),
    supply_add _ _ h₂ b₃,supply_add _ _ h₁ b₄,supply_add _ _ h₀ b₅]
  simp only [supply_mul,b,mono_moment hN]
  ring

theorem price_bound (hN : N=(k:ℝ)+m+3) (ha : 0 < a) (hb : a < 1) (hh : 0 < h)
    (hu : h ≤ 1/25) (hk : N*a=k+1) (he : N*h^2*(a*(1-a))=1)
    (hs : s=a*(1-a)*h) :
    aggregate k m (weight a s) ≤ N*(153/10) := by
  have np : 0 < N := by rw [hN];positivity
  have t := sub_pos.mpr hb
  have ps : 0 < s := by rw [hs];positivity
  have b : N*s*h=1 := by rw [hs]; linarith only [he]
  have c : N*s^2=a*(1-a) := by rw [hs];linear_combination (a*(1-a))*he
  have u₀ : moment k m a s N 0 = 1 := by
    rw [moment,Heat.central_zero,← hN,pow_zero,mul_one,div_self np.ne']
  have u₁ : moment k m a s N 1 = 0 := by
    unfold moment
    rw [Heat.central_one (by rw [← hN];exact hk),zero_div]
  have r := recurrence hN hk ps b c
  have p₂ := r 0
  have p₃ := r 1
  have p₄ := r 2
  have p₅ := r 3
  have p₆ := r 4
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_add,
    Nat.reduceAdd,u₀,u₁,one_mul,mul_zero,add_zero] at p₂ p₃ p₄ p₅ p₆
  have inv : 1/N ≤ 1/2500 := by
    have q : a*(1-a) ≤ 1/4 := by linarith only [sq_nonneg (2*a-1)]
    have z := mul_le_mul (pow_le_pow_left₀ hh.le hu 2) q
      (mul_pos ha t).le (by norm_num)
    rw [div_le_iff₀ np]
    linarith only [he,mul_le_mul_of_nonneg_left z np.le]
  have g : |(1-2*a)*h| ≤ 1/25 := by
    rw [abs_mul,abs_of_pos hh]
    refine (mul_le_of_le_one_left hh.le ?_).trans hu
    rw [abs_le]
    constructor <;> linarith only [ha,hb]
  rw [price_eq np]
  dsimp only
  rw [u₀,u₁,mul_zero,add_zero]
  apply mul_le_mul_of_nonneg_left _ np.le
  exact raw ⟨by positivity,inv⟩ g (by linarith only [p₂]) (by linarith only [p₃])
    (by linarith only [p₄]) (by linarith only [p₅]) (by linarith only [p₆])

end
end Prophet58.Skew
