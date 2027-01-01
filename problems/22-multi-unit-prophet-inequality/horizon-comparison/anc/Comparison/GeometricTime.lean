import Comparison.Increment

/-!
One positive averaging operator for any finite partition. Index zero
is the end of the partition, so a move from i+1 to i advances time.
All identities are finite, including at the absorbing endpoint.
-/
namespace Prophet58.Encounter.Wait
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600

structure Clock where
  M : ℝ
  pos : 0 < M
  h : ℕ → ℝ
  width : ∀ i, 0 ≤ h i

variable (c : Clock) {f g : ℕ → ℝ}

def Clock.step (c : Clock) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | i+1 => (step c f i + c.M*c.h i*f (i+1))/(1+c.M*c.h i)

def Clock.avg (c : Clock) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0 => fun f => f
  | b+1 => fun f => c.avg b (c.step f)

theorem Clock.denom (i : ℕ) : 0 < 1+c.M*c.h i :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg c.pos.le (c.width _))

theorem Clock.step_le (e : ∀ i, f i ≤ g i) (i : ℕ) :
    c.step f i ≤ c.step g i := by
  induction i with
  | zero => exact e 0
  | succ i a =>
    rw [Clock.step, Clock.step]
    exact div_le_div_of_nonneg_right
      (add_le_add a (mul_le_mul_of_nonneg_left (e _) (mul_nonneg c.pos.le (c.width _))))
      (c.denom _).le

theorem Clock.mono (b : ℕ) (e : ∀ i, f i ≤ g i) (i : ℕ) :
    c.avg b f i ≤ c.avg b g i := by
  induction b generalizing f g with
  | zero => exact e _
  | succ b a => exact a (c.step_le e)

theorem Clock.step_plane (a d r : ℝ) (f g : ℕ → ℝ) (i : ℕ) :
    c.step (fun j => a*f j+d*g j+r) i = a*c.step f i+d*c.step g i+r := by
  induction i with
  | zero => rfl
  | succ i h =>
    rw [Clock.step,h,Clock.step,Clock.step]
    field_simp [(c.denom i).ne']
    ring

theorem Clock.plane (b : ℕ) (a d r : ℝ) (f g : ℕ → ℝ) (i : ℕ) :
    c.avg b (fun j => a*f j+d*g j+r) i = a*c.avg b f i+d*c.avg b g i+r := by
  induction b generalizing f g with
  | zero => rfl
  | succ b h =>
    have e : c.step (fun j => a*f j+d*g j+r) =
        fun j => a*c.step f j+d*c.step g j+r :=
      funext (c.step_plane a d r f g)
    simp only [Clock.avg,e,h]

theorem Clock.const (b : ℕ) (r : ℝ) (i : ℕ) :
    c.avg b (fun _ => r) i = r := by
  simpa using c.plane b 0 0 r (fun _ => 0) (fun _ => 0) i

theorem Clock.scale (b : ℕ) (a : ℝ) (f : ℕ → ℝ) (i : ℕ) :
    c.avg b (fun j => a*f j) i = a*c.avg b f i := by
  simpa using c.plane b a 0 0 f f i

theorem Clock.plus (b : ℕ) (f g : ℕ → ℝ) (i : ℕ) :
    c.avg b (fun j => f j+g j) i = c.avg b f i+c.avg b g i := by
  simpa using c.plane b 1 1 0 f g i

theorem Clock.minus (b : ℕ) (f g : ℕ → ℝ) (i : ℕ) :
    c.avg b (fun j => f j-g j) i = c.avg b f i-c.avg b g i := by
  simpa [sub_eq_add_neg] using c.plane b 1 (-1) 0 f g i

/-- A bound on the right derivative becomes a one-step difference
after averaging. No mesh size restriction or loss is necessary. -/
theorem Clock.step_bound (e : g 0 ≤ 0)
    (l : ∀ i, c.h i*g (i+1) ≤ f i-f (i+1)) (i : ℕ) :
    c.step g i ≤ c.M*(c.step f i-f i) := by
  induction i with
  | zero => simpa only [Clock.step,sub_self,mul_zero] using e
  | succ i a =>
    rw [Clock.step,Clock.step]
    have r := c.denom i
    rw [div_sub' r.ne', ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ r.le
    linarith only [a,mul_le_mul_of_nonneg_left (l i) c.pos.le]

theorem Clock.advance (e : g 0 ≤ 0)
    (l : ∀ i, c.h i*g (i+1) ≤ f i-f (i+1)) (b i : ℕ) :
    c.avg (b+1) g i ≤ c.M*(c.avg (b+1) f i-c.avg b f i) := by
  have d := c.mono b (c.step_bound e l) i
  rw [Clock.scale,Clock.minus] at d
  exact d

theorem Clock.time (t : ℕ → ℝ)
    (l : ∀ i, t i-t (i+1) ≤ c.h i) (b i : ℕ) :
    c.M*(c.avg b t i-t i) ≤ b := by
  induction b with
  | zero => simp [Clock.avg]
  | succ b a =>
    have h := c.advance (g:=fun _ => -1) (f:=fun i => (-1)*t i) (by norm_num)
      (fun j => by dsimp only; linarith only [l j]) b i
    rw [Clock.const,Clock.scale,Clock.scale] at h
    rw [Nat.cast_succ]
    linarith only [h,a]

#print axioms Clock.time
#print axioms Clock.advance
end
end Prophet58.Encounter.Wait
