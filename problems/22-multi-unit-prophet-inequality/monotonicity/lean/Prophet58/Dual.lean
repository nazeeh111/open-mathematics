import Prophet58.Feedback

/-!
The dual derivation of the cost transfer. The input consists of a
continuous function of the odds and any array of supporting lines.
All support inequalities are integrated against the actual beta
multiplier. The variable y is indexed by the binary history. Two
histories ending at the same (j,b) may have different y.
-/

namespace Prophet58.Dual
noncomputable section
open MeasureTheory

abbrev Array2 := ℕ → ℕ → ℝ

def previous (W : Array2) (j : ℕ) : ℕ → ℝ
  | 0 => if j = 0 then 0 else -1
  | b+1 => W j b

def H (W : Array2) (j b : ℕ) := W j b - previous W j b
def A (W : Array2) (j b : ℕ) := W (j+1) b - W j b

structure Supports (R : ℝ → ℝ) (W : Array2) : Prop where
  continuous : Continuous R
  left : ∀ j, W j 0 = 0
  bottom : ∀ b, W 0 b = 0
  increment : ∀ j b, 0 ≤ H W (j+1) b
  line : ∀ j b z, 0 ≤ z → R z ≤ A W j b + z*H W (j+1) b

def adjusted (W : Array2) (M : ℝ) (j b : ℕ) (y : ℝ) :=
  (M-y)*W j b + y*previous W j b

theorem correction (W : Array2) (M : ℝ) (j b : ℕ) (y : ℝ) :
    adjusted W M j b y =
      ((M-b)*W j b + b*previous W j b) - (y-b)*H W j b := by
  unfold adjusted H
  ring

def density (m : ℕ) (R : ℝ → ℝ) (p x : ℝ) :=
  x^m * (p*R ((1-p)*x/p))

def amount (m : ℕ) (R : ℝ → ℝ) (p : ℝ) :=
  (m+1:ℝ)*(m+2:ℝ)*(∫ x in (0:ℝ)..1, density m R p x)

variable {R : ℝ → ℝ} {W : Array2}

theorem integrated (h : Supports R W) (m j b : ℕ) {p l u : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hl : 0 ≤ l) (hu : l ≤ u) :
    (m+1:ℝ)*(m+2:ℝ)*(∫ x in l..u, density m R p x) ≤
      p*(takeMass m u-takeMass m l)*A W j b +
      (1-p)*(passMass m u-passMass m l)*H W (j+1) b := by
  let L := fun x : ℝ => x^m*(p*A W j b)
  let V := fun x : ℝ => x^(m+1)*((1-p)*H W (j+1) b)
  have hR := h.continuous
  have c : Continuous (density m R p) := by unfold density; fun_prop
  have a : Continuous L := by unfold L; fun_prop
  have d : Continuous V := by unfold V; fun_prop
  have e := a.intervalIntegrable (μ := volume) l u
  have f := d.intervalIntegrable (μ := volume) l u
  have rel : (∫ x in l..u, density m R p x) ≤ ∫ x in l..u, L x + V x := by
    apply intervalIntegral.integral_mono_on hu (c.intervalIntegrable _ _) (e.add f)
    intro x hx
    have hx' := hl.trans hx.1
    have hz : 0 ≤ (1-p)*x/p :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hp') hx') hp.le
    have line := mul_le_mul_of_nonneg_left (h.line j b _ hz) hp.le
    rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hp.ne'] at line
    apply le_trans (mul_le_mul_of_nonneg_left line (pow_nonneg hx' m)) (le_of_eq ?_)
    unfold L V
    rw [pow_succ]
    ring
  rw [intervalIntegral.integral_add e f] at rel
  unfold L V at rel
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const] at rel
  have h₁ := Beta.power_segment m l u
  have h₂ := Beta.power_segment (m+1) l u
  rw [Nat.cast_succ, show (m:ℝ)+1+1=m+2 by ring] at h₂
  refine (mul_le_mul_of_nonneg_left rel (by positivity : 0 ≤ (m+1:ℝ)*(m+2:ℝ))).trans
      (le_of_eq ?_)
  unfold takeMass passMass
  rw [← mul_sub,← h₁,← mul_sub,← h₂]
  ring

theorem shared (h : Supports R W) (m j b : ℕ) {p d y : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hy : y ≤ req p (takeMass m d) (passMass m d)) :
    amount m R p +
      mix p (adjusted W (m+2) j (b+1) (takeMass m d))
        (adjusted W (m+2) (j+1) b (passMass m d)) ≤
      adjusted W (m+2) (j+1) (b+1) y := by
  have l := integrated h m j (b+1) hp hp' hd hd'
  have r := integrated h m j b hp hp' (le_refl 0) hd
  have hr := h.continuous
  have c : Continuous (density m R p) := by unfold density; fun_prop
  have e := intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (μ := volume) 0 d) (c.intervalIntegrable (μ := volume) d 1)
  have z := mul_nonneg (sub_nonneg.mpr hy) (h.increment j (b+1))
  unfold amount
  rw [← e,mul_add]
  simp only [show takeMass m 1=m+2 by simp [takeMass],
    show takeMass m 0=0 by simp [takeMass],
    show passMass m 1=m+1 by simp [passMass],
    show passMass m 0=0 by simp [passMass],
    H,A,adjusted,previous,req,mix] at l r z ⊢
  linarith only [l,r,z]

theorem telescope (h : Supports R W) {m j b : ℕ} {y cap : ℝ} {t : Tree}
    {P : Functional} (ha : Allocated m t P) (ht : Fits j b t)
    (v : Valid (m+2) cap (feedback m) b y t) :
    sumFee (amount m R) t ≤ adjusted W (m+2) j b y + cost y t := by
  induction ha generalizing j b y with
  | full l =>
    cases ht
    have hz : ∀ b, previous W 0 b = 0 := by intro b; cases b <;> simp [previous,h.bottom]
    simp [adjusted,hz,h.bottom,sumFee,cost]
  | forced j P hj =>
    cases ht
    simp [adjusted,h.left,previous,sumFee,cost]
  | step P d hd hd' hs hr ihs ihr =>
    cases ht with
    | @step j b s r _ _ _ fs fr =>
      generalize hz : ((m:ℝ)+1)*d^(m+2)=z at v
      cases v with
      | step hy _ hp _ hp1 _ rule vs vr =>
        have hw := (skip_feasible hy hp1.le rule).2
        rw [show feedback m (((m:ℝ)+2)*d^(m+1))=passMass m d
          from feedback_at m hd] at hw vr
        have hm := shared h m j b hp hp1.le hd hd'
          (y := y) (by unfold req takeMass; linarith only [hw])
        have e := mix_mono hp.le hp1.le (ihs fs vs) (ihr fr vr)
        rw [mix_add] at e
        simp only [sumFee,cost,← hz]
        unfold takeMass passMass at *
        linarith only [hm,e]

theorem root (h : Supports R W) {m k : ℕ} {cap : ℝ} {t : Tree}
    {P : Functional} (ha : Allocated m t P) (ht : Fits (k+1) (m+2) t)
    (v : Valid (m+2) cap (feedback m) (m+2) (m+2) t) :
    sumFee (amount m R) t ≤ (m+2:ℝ)*W (k+1) (m+1) + cost (m+2) t := by
  simpa only [adjusted,sub_self,zero_mul,zero_add,previous] using telescope h ha ht v

end
end Prophet58.Dual
