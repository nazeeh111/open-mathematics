import Comparison.Support

/-! Interpolate the proposed step in the reciprocal selection budget.
The support is shared between endpoints. The test itself allows the
price coefficient and the proposed step to differ at the endpoints. -/
namespace Prophet58.Support
noncomputable section
open Set
set_option maxHeartbeats 800000

def At (K M μ : ℝ) (j : ℕ) (U V : ℝ → ℝ) (x z A s : ℝ) : Prop :=
  ∀ l : ℝ, 0 ≤ l →
    M*(U x - A) + l*K*(V (x-z) - (A-z*s)) ≤ μ*l^(j+1)

variable {K M L H m μ ν ρ z r t x A s : ℝ} {j : ℕ} {U V : ℝ → ℝ}

/-- Perspective convexity with different weights in the two parameters. -/
theorem perspective (v : Supported V)
    (a : 0 ≤ L) (b : 0 ≤ H)
    (lo : 0 ≤ t) (hi : t ≤ 1)
    (k : K = (1-t)*L+t*H)
    (g : K*z = (1-t)*L*r+t*H*x) (q : ℝ) :
    K*(V (q-z)-(A-z*s)) ≤
      (1-t)*L*(V (q-r)-(A-r*s)) + t*H*(V (q-x)-(A-x*s)) := by
  obtain ⟨d,f⟩ := v (q-z)
  have l := mul_le_mul_of_nonneg_left (f (q-r)) (mul_nonneg (sub_nonneg.mpr hi) a)
  have u := mul_le_mul_of_nonneg_left (f (q-x)) (mul_nonneg lo b)
  rw [k] at g ⊢
  linarith only [l,u,congrArg (fun y : ℝ => d*y) g,congrArg (fun y : ℝ => s*y) g]

theorem At.between {w : ℝ} (v : Supported V)
    (a : 0 ≤ L) (b : 0 ≤ H)
    (lo : 0 ≤ t) (hi : t ≤ 1)
    (k : K = (1-t)*L+t*H) (g : K*z = (1-t)*L*r+t*H*w)
    (fee : μ = (1-t)*ν+t*ρ)
    (f : At L M ν j U V x r A s) (u : At H M ρ j U V x w A s) :
    At K M μ j U V x z A s := by
  intro l hl
  have p := mul_le_mul_of_nonneg_left (perspective (A:=A) (s:=s) v a b lo hi k g x) hl
  rw [fee]
  linarith only [p,mul_le_mul_of_nonneg_left (f l hl) (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left (u l hl) lo]

theorem At.rise (a : 0 < m) (b : m ≤ M) (f : At K m μ j U V x z A s) :
    At K M μ j U V x z A s := by
  have e := f 0 le_rfl
  simp only [zero_mul,mul_zero,add_zero,zero_pow (Nat.succ_ne_zero j)] at e
  have h : U x - A ≤ 0 := nonpos_of_mul_nonpos_right e a
  exact fun l hl => (add_le_add (mul_le_mul_of_nonpos_right b h) le_rfl).trans (f l hl)

/-- When a common support at x is fixed, we can certify a whole range
of selection budgets with two proposals for the step length. -/
theorem interval {h₀ h₁ h g w : ℝ}
    (v : Supported V) (a : 0 < L) (b : L ≤ K) (c : K ≤ H)
    (d : 0 < m) (e : m ≤ M) (lo : 0 ≤ t) (hi : t ≤ 1)
    (k : K = (1-t)*L+t*H) (len : K*h = (1-t)*L*h₀+t*H*h₁)
    (ra : h₀*g ≤ r) (rb : h₁*g ≤ w)
    (line : ∀ y, A+(y-x)*s ≤ V y)
    (f : At L m μ j U V x r A s) (u : At H m μ j U V x w A s) :
    ∃ z, h*g ≤ z ∧ Test K M μ j U V x z := by
  have kp := a.trans_le b
  have hp := kp.trans_le c
  let z := ((1-t)*L*r+t*H*w)/K
  have p : K*z=(1-t)*L*r+t*H*w := mul_div_cancel₀ _ kp.ne'
  have q : h*g ≤ z := by
    apply le_of_mul_le_mul_left _ kp
    rw [← mul_assoc,len,p,add_mul,mul_assoc _ h₀,mul_assoc _ h₁]
    exact add_le_add (mul_le_mul_of_nonneg_left ra (mul_nonneg (sub_nonneg.mpr hi) a.le))
      (mul_le_mul_of_nonneg_left rb (mul_nonneg lo hp.le))
  exact ⟨z,q,A,s,line,At.rise d e (At.between v a.le hp.le lo hi k p (by ring) f u)⟩

theorem fraction (a : L ≤ K) (b : K ≤ H) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ K=(1-t)*L+t*H := by
  rcases (a.trans b).eq_or_lt with q|q
  · exact ⟨0,le_rfl,zero_le_one,by linarith only [q,a,b]⟩
  have e := sub_pos.mpr q
  refine ⟨(K-L)/(H-L),div_nonneg (sub_nonneg.mpr a) e.le,
    (div_le_one e).mpr (by linarith only [b]),?_⟩
  field_simp
  ring

end
end Prophet58.Support

