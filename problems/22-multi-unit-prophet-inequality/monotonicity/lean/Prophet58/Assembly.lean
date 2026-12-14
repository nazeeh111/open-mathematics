import Prophet58.Pricing
import Prophet58.Transfer
import Prophet58.Single

/-!
Combine a labelled policy, a local cost envelope, a tariff on the labels and
two numerical inequalities. This is an implication for each supplied set of
data. It does not assert existence of the input data at all horizons.
-/

namespace Prophet58
noncomputable section
open Real

/-- k slots, n draws at the shorter horizon. -/
def requested (k n : ℕ) : ℝ :=
  1/(1000*(n:ℝ))*√((k:ℝ)/(((n:ℝ)+1)*((n:ℝ)+1-k)))

theorem requested_pos {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    0 < requested k n := by
  have a : (k:ℝ) ≤ n := Nat.cast_le.mpr hn
  have b : 0 < (n:ℝ)+1-k := by linarith
  have c : 0 < n := hk.trans_le hn
  unfold requested
  positivity

theorem first_step (k : ℕ) :
    requested (k+1) (k+1) ≤ val (k+1) (k+1) - val (k+1) (k+2) := by
  unfold requested
  rw [Nat.cast_succ,show (k:ℝ)+1+1-(k+1)=1 by ring,mul_one,
      show (k:ℝ)+1+1=k+2 by ring]
  exact one_rejection k

def scale (k m : ℕ) : ℝ :=
  √(((k:ℝ)+1)*(m+2:ℝ)/((k:ℝ)+m+3))

theorem units {K M N n : ℝ} (hM : 0 < M) (hN : 0 < N) (hn : 0 < n) :
    1/(1000*n)*√(K/(N*M)) = (√(K*M/N)/1000)/(M*n) := by
  rw [show K*M/N=M^2*(K/(N*M)) by field_simp; ring,
    Real.sqrt_mul (sq_nonneg M),Real.sqrt_sq hM.le]
  field_simp
  ring

theorem normalize (k m : ℕ) :
    requested (k+1) (k+m+2) =
      (scale k m / 1000) / ((m+2:ℝ)*(k+m+2:ℝ)) := by
  unfold requested scale
  push_cast
  rw [show (k:ℝ)+m+2+1-(k+1)=m+2 by ring,
      show (k:ℝ)+m+2+1=k+m+3 by ring]
  exact units (by positivity) (by positivity) (by positivity)

theorem tighten {M cap p : ℝ} {f g : ℝ → ℝ} {U : ℕ → ℝ → ℝ}
    (h : Envelope M cap f g U) (hle : p ≤ cap) :
    Envelope M p f g U where
  nonnegative := h.nonnegative
  terminal := h.terminal
  fee := fun x h1 h2 => h.fee x h1 (h2.trans hle)
  step := fun b x w h0 h1 h2 => h.step b x w h0 h1 (h2.trans hle)

/-- Put the moment calculation and the cost bound together. The pooled mass
factor r can be arbitrary. The right side is the shorter infimum over all
nonnegative probability laws of finite positive mean. -/
theorem priced_transfer
    {m k : ℕ} {A : Functional} {p r cap s u H₀ c e z : ℝ}
    {g F : ℝ → ℝ} {U : ℕ → ℝ → ℝ}
    (schedule : Schedule p (k+1) (m+2) A) (hp : p < 1)
    (pool : Pooled k m r A)
    (rule : Tariff p g F e z) (hz : 0 ≤ z)
    (hle : p ≤ cap) (env : Envelope (m+2) cap (feedback m) g U)
    (entropy : info k m ≤ H₀)
    (small : c/(k+1:ℝ) ≤ 1)
    (ratePos : 0 < s+u-H₀/(k+1:ℝ))
    (tilt : stoppedMoment (rate k m) s (forcePrice (rate k m) u) (k+1) (m+2)
      < exp (-H₀-(s+u-H₀/(k+1:ℝ))*c))
    (margin : U (m+2) (m+2) + r*aggregate k m F + e*(m+2:ℝ) +
      scale k m / 1000 ≤ (1+z)*c) :
    requested (k+1) (k+m+2) ≤ val (k+1) (k+m+2) - r := by
  obtain ⟨t,ht,hv,ha,hpr⟩ :=
    mark schedule hp m (show 0 ≤ (m+2:ℝ) by positivity) le_rfl
  have paid := charge rule pool hpr
  have h1 := deficit_test ha hv ht pool entropy small ratePos tilt
  have h2 := mul_le_mul_of_nonneg_left h1.le (add_nonneg zero_le_one hz)
  rw [(exact_masses ha ht pool).1] at paid
  rw [normalize,le_sub_iff_add_le,add_comm]
  exact transfer ht hv ha pool (tighten env hle)
    (div_nonneg (sqrt_nonneg _) (by norm_num))
    (by linarith only [h2,paid,margin])

end
end Prophet58
