import Prophet58.PolarSlope

/-! A secant estimate valid up to and including the singular endpoint.
The deterministic weights are the true jump sizes at integer positions. -/
namespace Prophet58.Geom
noncomputable section
set_option maxHeartbeats 800000

def innovation (m : ℕ) (w : ℝ) := 1+feedback m w-w
def model (m b : ℕ) := max 0 (min 1 (innovation m b))
def slope (m : ℕ) (x : ℝ) := (x-feedback m x)/x

variable {m b : ℕ} {w x y : ℝ}

theorem innovation_range (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2) :
    0 ≤ innovation m w ∧ innovation m w ≤ 1 := by
  obtain ⟨d,hd,e,h⟩ := Pair.chart m hw hu
  unfold innovation
  rw [h,e]
  exact Bulk.jump_range m hd

theorem model_nn (m b : ℕ) : 0 ≤ model m (b+1) := le_max_left _ _
theorem model_le (m b : ℕ) : model m (b+1) ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem model_eq (hb : b ≤ m+2) : model m b = innovation m b := by
  have r := innovation_range (Nat.cast_nonneg b) (by exact_mod_cast hb : (b:ℝ) ≤ m+2)
  exact (congrArg (max (0:ℝ)) (min_eq_right r.2)).trans (max_eq_right r.1)

private theorem ordered (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ (m:ℝ)+2) :
    innovation m y ≤ innovation m x ∧ y*feedback m x ≤ x*feedback m y := by
  obtain ⟨d,hd,e⟩ := Polar.contact m hx (h.trans hy)
  obtain ⟨t,ht,k⟩ := Polar.contact m (hx.trans h) hy
  constructor
  · unfold innovation
    linarith only [k,Polar.tangent m hx (h.trans hy) ht.1,
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left (Polar.tangent m (hx.trans h) hy hd.1) hx,
    mul_nonneg (sub_nonneg.mpr h) (pow_nonneg hd.1 (m+2))]

theorem secant (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2) (hx : 0 < x)
    (hx' : x ≤ (m:ℝ)+2) :
    (innovation m w-innovation m x)^2 ≤ (slope m x)^2*(w-x)^2 := by
  have he : slope m x*x = x-feedback m x := div_mul_cancel₀ _ hx.ne'
  have sc := congrArg (fun t : ℝ => w*t) he
  have sb := congrArg (fun t : ℝ => x*t) he
  dsimp only at sc sb
  rw [← mul_pow]
  rcases le_total w x with h|h
  · obtain ⟨a,c⟩ := ordered hw h hx'
    have r : innovation m w-innovation m x ≤ -(slope m x*(w-x)) := by
      apply le_of_mul_le_mul_left _ hx
      unfold innovation
      linarith only [c,sc,sb]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr a) r 2).trans_eq (neg_sq _)
  obtain ⟨a,c⟩ := ordered hx.le h hu
  have r : innovation m x-innovation m w ≤ slope m x*(w-x) := by
    apply le_of_mul_le_mul_left _ hx
    unfold innovation
    linarith only [c,sc,sb]
  rw [sub_sq_comm]
  exact pow_le_pow_left₀ (sub_nonneg.mpr a) r 2

theorem local_error (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2) (hb : b+1 ≤ m+2) :
    (innovation m w-model m (b+1))^2 ≤
      2*(slope m (↑(b+1:ℕ)))^2*(1+(feedback m w-b)^2) := by
  have r := (innovation_range hw hu)
  have a := secant hw hu (by positivity : 0 < (↑(b+1:ℕ):ℝ)) (by exact_mod_cast hb)
  rw [model_eq hb]
  apply a.trans
  rw [mul_assoc (2:ℝ),mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have z := pow_le_pow_left₀ r.1 r.2 2
  have u := sq_nonneg (feedback m w-b+innovation m w)
  unfold innovation at z u
  rw [Nat.cast_succ]
  linarith only [z,u]

end
end Prophet58.Geom
