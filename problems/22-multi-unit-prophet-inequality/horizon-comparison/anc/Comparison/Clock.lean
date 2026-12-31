import Comparison.Bound
import Comparison.Interpolation

/-! Use the remaining probability of a deletion as the time coordinate.
The two children now use different amounts of time. Their weighted
average time consumption is still exactly the probability of a pass.
A single upper jump at each time works for all positions in space. -/
namespace Prophet58.Support.Clock
open Channel Set
noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {p y x h g z d K M μ t v u : ℝ} {j k m : ℕ} {V A B D : ℝ → ℝ}

/-- Replacing the jump by a larger one is valid even with distinct child
profiles. Here the mean is fixed, and the zero jump has its own test. -/
theorem stretch (a : Supported A) (b : Supported B)
    (pl : 0 ≤ p) (pu : p ≤ 1) (gl : 0 ≤ g) (gu : g ≤ z)
    (atZero : mix p (A x) (B x) ≤ v)
    (atEnd : mix p (A (x-(1-p)*z)) (B (x+p*z)) ≤ v) :
    mix p (A (x-(1-p)*g)) (B (x+p*g)) ≤ v := by
  obtain ⟨s,sl,su,eq⟩ := fraction gl gu
  obtain ⟨r,ar⟩ := a (x-(1-p)*g)
  obtain ⟨t,bt⟩ := b (x+p*g)
  have l := sub_nonneg.mpr su
  have one : A (x-(1-p)*g) ≤ (1-s)*A x+s*A (x-(1-p)*z) := by
    rw [eq] at ar ⊢
    linarith only [mul_le_mul_of_nonneg_left (ar x) l,
      mul_le_mul_of_nonneg_left (ar (x-(1-p)*z)) sl]
  have two : B (x+p*g) ≤ (1-s)*B x+s*B (x+p*z) := by
    rw [eq] at bt ⊢
    linarith only [mul_le_mul_of_nonneg_left (bt x) l,
      mul_le_mul_of_nonneg_left (bt (x+p*z)) sl]
  refine (mix_mono pl pu one two).trans ?_
  unfold mix at *
  linarith only [mul_le_mul_of_nonneg_left atZero l,mul_le_mul_of_nonneg_left atEnd sl]

/-- F is the current upper bound. The next bound after spending r units
of time lies below F-rD. D is measured per unit of y. -/
def after (V D : ℝ → ℝ) (r x : ℝ) := V x - r * D x

theorem after_support (a : Supported V) (b : Supported (after V D 1))
    (tl : 0 ≤ t) (tu : t ≤ 1) : Supported (after V D t) := by
  intro x
  obtain ⟨s,g⟩ := a x
  obtain ⟨r,f⟩ := b x
  refine ⟨(1-t)*s+t*r,fun y => ?_⟩
  unfold after at *
  linarith only [mul_le_mul_of_nonneg_left (g y) (sub_nonneg.mpr tu),
    mul_le_mul_of_nonneg_left (f y) tl]

/-- A fixed spatial shift z. The incoming information determines only
the time spent on each branch and the price parameter. -/
def Test (K M μ : ℝ) (j : ℕ) (V D : ℝ → ℝ) (x z p g : ℝ) : Prop :=
  ∃ L r : ℝ, (∀ t, L+(t-x)*r ≤ V t) ∧
    let l := M/K * odds p
    M * (V x - L) + l*K*(V (x-z) - (L-z*r)) ≤
      M * ((1-p*g)*D x + p*g*D (x-z)) + μ*l^(j+1)

theorem Test.bound (a : Test K M μ j V D x z p g)
    (kp : 0 < K) (mp : 0 < M) (pu : p < 1) :
    mix p (after V D ((1-p)*g) (x-z)) (after V D (1-p*g) x)
      ≤ V (x-p*z) + factor K M μ j * pay j p := by
  obtain ⟨L,r,line,f⟩ := a
  have hp := sub_pos.mpr pu
  have c : (1-p)/M*(M/K*odds p*K) = p := by
    unfold odds
    field_simp
    ring
  have e : (1-p)/M * (μ*(M/K*odds p)^(j+1)) = factor K M μ j * pay j p := by
    rw [factor,pay,mul_pow]
    ring
  dsimp only at f
  have q := mul_le_mul_of_nonneg_left f (div_pos hp mp).le
  rw [mul_add,← mul_assoc,div_mul_cancel₀ _ mp.ne',← mul_assoc _ (M/K*odds p*K),c,
    mul_add ((1-p)/M) (M*_),e,← mul_assoc,div_mul_cancel₀ _ mp.ne'] at q
  have a0 := line (x-p*z)
  unfold mix after
  linarith only [q,a0]

theorem move (a : Supported V) (b : Supported (after V D 1)) (nn : ∀ x, 0 ≤ D x)
    (kp : 0 < K) (mp : 0 < M) (mu : 0 ≤ μ) (pl : 0 < p) (pu : p < 1)
    (gl : 0 ≤ g) (gu : g ≤ 1) (d0 : 0 ≤ d) (dz : d ≤ z)
    (test : ∀ u, Test K M μ j V D u z p g) :
    mix p (after V D ((1-p)*g) (x-(1-p)*d))
      (after V D (1-p*g) (x+p*d)) ≤ V x + factor K M μ j * pay j p := by
  have l := sub_pos.mpr pu
  have f : 0 ≤ factor K M μ j * pay j p := by
    unfold factor pay odds
    positivity
  have y := mul_nonneg pl.le gl
  have ah := after_support a b (mul_nonneg l.le gl)
    (mul_le_one₀ (sub_le_self _ pl.le) gl gu)
  have bh := after_support a b (sub_nonneg.mpr (mul_le_one₀ pu.le gl gu)) (sub_le_self _ y)
  apply stretch ah bh pl.le pu.le d0 dz
  · unfold mix after
    linarith only [mul_nonneg l.le (nn x),f]
  have h := (test (x+p*z)).bound kp mp pu
  rw [add_sub_cancel_right, show x+p*z-z=x-(1-p)*z by ring] at h
  exact h

end
end Prophet58.Support.Clock

