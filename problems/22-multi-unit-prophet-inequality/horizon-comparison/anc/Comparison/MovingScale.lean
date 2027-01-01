import Comparison.EarlyFrame
import Comparison.Unbounded

/-! Vary the scale of a time table with the reciprocal pass budget.
This keeps the unit of the final gain nearly constant even when
the numbers of passes and places are comparable. -/
namespace Prophet58.Encounter.Wait
open Set Affine
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 6500

def rescale (ρ M : ℝ) := 1+ρ/M

variable {L j k m : ℕ} {K P M ρ μ C B t y u v d : ℝ} {W H : ℝ → ℝ}

theorem scale_pos (p : 0 ≤ ρ) (m : 0 < M) : 0 < rescale ρ M := by
  unfold rescale
  positivity

theorem scale_size (kp : 0 < K) (mp : 0 < M) (l : K ≤ 2*ρ) :
    Real.sqrt K ≤ rescale ρ M * size K M := by
  have v := scale_pos (by linarith only [kp,l] : 0 ≤ ρ) mp
  have h := size_pos kp mp
  rw [← sq_le_sq₀ (by positivity) (mul_pos v h).le,Real.sq_sqrt kp.le,mul_pow]
  apply le_of_mul_le_mul_right _ (add_pos kp mp)
  rw [mul_assoc,size_sq kp mp]
  have id : rescale ρ M ^ 2*(K*M) = K*(M+ρ)^2/M := by
    unfold rescale
    field_simp
    ring
  rw [id,le_div_iff₀ mp]
  linarith only [mul_le_mul_of_nonneg_left l (mul_pos kp mp).le,
    mul_nonneg kp.le (sq_nonneg ρ)]

theorem Contact.extend_scale
    (f : Contact L j t (1/P) K P (rescale ρ P) μ u v y W H)
    (g : direction L t 0 1 u d) (r : ∀ z ∈ Icc y 1, W z-W y ≤ d*(z-y))
    (pos : 0 < P) (l : P ≤ M) :
    Contact L j t (1/M) K M (rescale ρ M) μ u (mix (P/M) v d) y W H := by
  have mp := pos.trans_le l
  have pl := div_nonneg pos.le mp.le
  have pu : P/M ≤ 1 := (div_le_one mp).mpr l
  have fm : M*(P/M)=P := mul_div_cancel₀ _ mp.ne'
  have q : P/M*(1/P)=1/M := by field_simp;ring
  have w : rescale ρ M = mix (P/M) (rescale ρ P) 1 := by
    unfold rescale mix
    field_simp
    ring
  constructor
  · intro X Xp
    have h := mix_mono pl pu (f.guard X Xp) (g X Xp)
    rw [← q,w]
    unfold mix at h ⊢
    linarith only [h]
  intro i hi z hz a ha
  have h := f.price i hi z hz a ha
  have v₀ := mul_le_mul_of_nonneg_left (r z hz)
    (mul_nonneg mp.le (sub_nonneg.mpr pu))
  rw [← fm] at h
  unfold mix
  linarith only [h,v₀]

theorem open_scale (p : 0 < P) (l : P ≤ (m:ℝ)+2)
    (a : 1/P ≤ t) (b : C*t ≤ B)
    (lo : 0 ≤ ρ) (small : ρ ≤ C) (big : C ≤ P+ρ) (q : 0 ≤ μ)
    (pay : ∀ z : ℝ, 0 ≤ z → z*((k:ℝ)+1) ≤ C+μ*z^(j+1)) :
    Opening k m j (rescale ρ (m+2)) μ C (B/rescale ρ (m+2)) t := by
  have mp := p.trans_le l
  have sp := scale_pos lo mp
  refine ⟨sp,(one_div_le_one_div_of_le p l).trans a,lo.trans small,?_,?_,q,?_⟩
  · rw [rescale,mul_add,mul_one,mul_div_cancel₀ _ mp.ne']
    exact big.trans (by linarith only [l])
  · rw [mul_div_cancel₀ _ sp.ne']
    exact b
  intro z hz
  have e : rescale ρ (m+2) - 1/((m:ℝ)+2)*C ≤ 1 := by
    rw [rescale,one_div,inv_mul_eq_div]
    linarith only [div_le_div_of_nonneg_right small mp.le]
  exact (mul_le_of_le_one_right (by positivity) e).trans (pay z hz)

#print axioms Contact.extend_scale
#print axioms open_scale
#print axioms scale_size
end
end Prophet58.Encounter.Wait
