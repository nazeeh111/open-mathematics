import Prophet58.AffineBlend

/-! Interpret the power and displacement tests over the reals.
All subtractions of naturals occurring in a jump guarded by a
strict inequality have their exact real value. -/
namespace Prophet58.Affine.Grid
noncomputable section

theorem power_test (n : ℕ) {a X Y : ℝ} (hn : 0 < (n:ℝ)) (ha : 0 < a)
    (h : X^(n+1)*(n:ℝ)^n ≤ Y^n*(n+1:ℝ)^(n+1)*a) :
    (X/(a*((n:ℝ)+1)))^(n+1) ≤ (Y/(a*n))^n := by
  rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity),
      mul_pow,mul_pow,pow_succ a n]
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg ha.le n)]

namespace Data

def low (d : Data) := (d.a:ℝ)/P
def high (d : Data) := (d.q:ℝ)/P
def step (d : Data) (i : ℕ) := (read d.jumps i:ℝ)/J
def x (d : Data) (i : ℕ) := (i:ℝ)/d.R
def val (d : Data) (b i : ℕ) := (read (d.row b) i:ℝ)/S

variable (d : Data)

theorem widthL (ha : d.a ≤ P) (i : ℕ) :
    (1-d.low)*d.step i=d.left i/(T:ℝ) := by
  unfold left low step
  rw [Nat.cast_mul,Nat.cast_sub ha,Tdef]
  have h := Ppos
  have g := Jpos
  field_simp

theorem widthR (i : ℕ) : d.high*d.step i=d.right i/(T:ℝ) := by
  unfold right high step
  rw [Nat.cast_mul,Tdef]
  ring

theorem pass (hn : 0 < d.n) (hr : 0 < d.R) (ha : d.a ≤ P)
    (i : ℕ) (ok : d.jump i = true) :
    d.step i=1 ∨ guard (d.n+1) d.low (d.x i) (d.step i) := by
  simp only [jump,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with one|⟨⟨⟨_,l⟩,r⟩,e⟩
  · left
    rw [step,one,div_self Jpos.ne']
  right
  have hp := Tpos
  have hq := Ppos
  have hj := Jpos
  have a : 0 < (d.R:ℝ) := Nat.cast_pos.mpr hr
  have b : 0 < (d.n:ℝ) := Nat.cast_pos.mpr hn
  let X := i*T-d.R*d.left i
  let Y := i*T+d.R*(d.a*read d.jumps i)-d.R*T
  have h : 0 < X := Nat.sub_pos_of_lt l
  have Xeq : (X:ℝ)=i*(T:ℝ)-d.R*d.left i := by
    unfold X
    rw [Nat.cast_sub l.le,Nat.cast_mul,Nat.cast_mul]
  have Yeq : (Y:ℝ)=i*(T:ℝ)+d.R*(d.a*(read d.jumps i:ℝ))-d.R*T := by
    unfold Y
    rw [Nat.cast_sub r,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  have test : (X:ℝ)^(d.n+1)*(d.n:ℝ)^d.n ≤
      (Y:ℝ)^d.n*(d.n+1:ℝ)^(d.n+1)*(d.R*(T:ℝ)) := by exact_mod_cast e
  have h₁ := power_test d.n b (mul_pos a hp) test
  refine origin d.n (show 0 ≤ d.step i from div_nonneg (by positivity) hj.le)
    (div_pos (Nat.cast_pos.mpr h) (by positivity))
    (div_nonneg (Nat.cast_nonneg _) (by positivity)) ?_ ?_ h₁
  · rw [d.widthL ha,Xeq,x]
    field_simp
    ring
  · rw [Yeq,x,low,step,Tdef]
    field_simp
    ring

end Data
end
end Prophet58.Affine.Grid
