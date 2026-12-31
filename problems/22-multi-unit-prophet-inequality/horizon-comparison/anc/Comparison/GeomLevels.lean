import Comparison.Slope

/-! A common power at the smallest pass budget suffices throughout
the larger pass budgets. The tests are affine in reciprocal pass
budget with the selection coefficient fixed. -/
namespace Prophet58.Encounter
open Set
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500

def kernel (n : ℕ) (x : ℝ) := (max 0 (1-x/n))^n

theorem kernel_step {n : ℕ} (h : 0 < n) (x : ℝ) :
    kernel n x ≤ kernel (n+1) x := by
  unfold kernel
  rcases le_total (1-x/(n:ℝ)) 0 with l|l
  · rw [max_eq_left l,zero_pow h.ne']
    exact pow_nonneg (le_max_left _ _) _
  rw [max_eq_right l]
  let y := 1-x/(n:ℝ)
  let z := max 0 (1-x/((n+1:ℕ):ℝ))
  have f : (n:ℝ)*y+1 ≤ ((n:ℝ)+1)*z := by
    have t := mul_le_mul_of_nonneg_left
      (show 1-x/((n+1:ℕ):ℝ) ≤ z from le_max_right _ _)
      (show (0:ℝ) ≤ n+1 by positivity)
    dsimp only [y]
    have a : (n:ℝ) ≠ 0 := by positivity
    rw [Nat.cast_succ] at t
    rw [mul_sub,mul_one,mul_div_cancel₀ _ a]
    rw [mul_sub,mul_one,mul_div_cancel₀ _ (show (n:ℝ)+1 ≠ 0 by positivity)] at t
    linarith only [t]
  have t := tangent n (show 0 ≤ z from le_max_left _ _) l
  have r := mul_le_mul_of_nonneg_right f (pow_nonneg l n)
  change y^n ≤ z^(n+1)
  change ((n:ℝ)+1)*z*y^n ≤ z^(n+1)+(n:ℝ)*y^(n+1) at t
  change ((n:ℝ)*y+1)*y^n ≤ ((n:ℝ)+1)*z*y^n at r
  rw [pow_succ y n] at t
  linarith only [t,r]

theorem kernel_mono {n N : ℕ} (h : 0 < n) (l : n ≤ N) (x : ℝ) :
    kernel n x ≤ kernel N x := by
  induction N, l using Nat.le_induction with
  | base => exact le_rfl
  | succ N e ih => exact ih.trans (kernel_step (h.trans_le e) x)

structure Door (L : ℕ) (t δ s u v : ℝ) : Prop where
  edge : s*(t-1) ≤ δ*u
  bound : ∀ x : ℝ, 0 ≤ x → s*(1-t*x-kernel L x) ≤ u-δ*x*u-v

variable {m b L : ℕ} {s t δ u v d : ℝ}

theorem Door.atStep (a : Door L t δ s u v) (lp : 0 < L)
    (lo : L ≤ m+2) (g : 0 ≤ s)
    (dt : ((m:ℝ)+2)*δ = 1) (tm : ((m:ℝ)+2)*t = b+1) :
    guard m b s u v := by
  have mp : 0 < (m:ℝ)+2 := by positivity
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a.edge mp.le,
      congrArg (fun y => s*y) tm,congrArg (fun y => u*y) dt]
  intro q h
  let x := ((m:ℝ)+2)*(1-q)
  have eq : kernel (m+2) x = q^(m+2) := by
    rw [kernel,show ((m+2:ℕ):ℝ)=(m:ℝ)+2 by push_cast; rfl]
    dsimp only [x]
    rw [mul_div_cancel_left₀ _ mp.ne', sub_sub_cancel, max_eq_right h.1]
  have p := a.bound x (mul_nonneg mp.le (sub_nonneg.mpr h.2))
  have r := kernel_mono lp lo x
  rw [eq] at r
  have e : t*x = ((b:ℝ)+1)*(1-q) := by
    dsimp only [x]
    rw [← mul_assoc,mul_comm t,tm]
  have f : δ*x = 1-q := by
    dsimp only [x]
    rw [← mul_assoc,mul_comm δ,dt,one_mul]
  rw [e,f] at p
  linarith only [p,mul_le_mul_of_nonneg_left r g]

/-- Two endpoints suffice for a lower tangent to the power. -/
theorem one_tangent (n : ℕ) (sd : 0 ≤ d) (gs : 0 ≤ s)
    (edge : s*(t-1) ≤ δ*u)
    (slope : 0 ≤ t*s-δ*u)
    (left : s*(1-((n:ℝ)+1)*d^n+(n:ℝ)*d^(n+1)) ≤ u-v)
    (right : s*(1+(n:ℝ)*d^(n+1)) ≤ u-v+((n:ℝ)+1)*(t*s-δ*u)) :
    Door (n+1) t δ s u v := by
  refine ⟨edge,?_⟩
  intro x hx
  let l := (n:ℝ)+1
  have pl : 0 < l := by dsimp [l]; positivity
  rcases le_total x l with a|a
  · have y : 0 ≤ 1-x/l := sub_nonneg.mpr ((div_le_one pl).mpr a)
    have f := tangent n y sd
    change l*(1-x/l)*d^n ≤ _ at f
    rw [mul_sub,mul_one,mul_div_cancel₀ _ pl.ne'] at f
    have ex : kernel (n+1) x = (1-x/l)^(n+1) := by
      rw [kernel,Nat.cast_succ,max_eq_right y]
    rw [ex]
    apply le_of_mul_le_mul_left _ pl
    have p := mul_le_mul_of_nonneg_left f (mul_nonneg pl.le gs)
    have q := mul_le_mul_of_nonneg_left left (sub_nonneg.mpr a)
    have r := mul_le_mul_of_nonneg_left right hx
    dsimp only [l] at p q r ⊢
    linarith only [p,q,r]
  have g := mul_nonneg gs (pow_nonneg (le_max_left 0 (1-x/((n+1:ℕ):ℝ))) (n+1))
  have w := mul_nonneg (sub_nonneg.mpr a) slope
  have y := mul_nonneg (mul_nonneg gs (Nat.cast_nonneg (α:=ℝ) n))
    (pow_nonneg sd (n+1))
  unfold kernel
  dsimp only [l] at w
  linarith only [right,g,w,y]

#print axioms Door.atStep
#print axioms one_tangent
end
end Prophet58.Encounter
