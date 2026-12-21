import Direct.FanLens

/-! The mixed differences of threshold gates and the exact terminal coefficient. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 2000000

/-- An alternating difference in c coordinates of a threshold on those
coordinates and the remaining complex values. The first argument is the
number of additional successes required. -/
def pass : ℕ → List ℂ → ℂ
  | 0, _ => 1
  | _+1, [] => 0
  | k+1, x::xs => (1-x) * pass (k+1) xs + x * pass k xs

/-- Iterate the difference operator before evaluating the remaining variables. -/
def gap : ℕ → ℕ → List ℂ → ℂ
  | 0, k, xs => pass k xs
  | c+1, k, xs => gap c (k-1) xs - gap c k xs

theorem pass_cons (k : ℕ) (x : ℂ) (xs : List ℂ) :
    pass k (x::xs) = (1-x) * pass k xs + x * pass (k-1) xs := by
  cases k
  · simp [pass]
  rfl

theorem gap_cons (c k : ℕ) (x : ℂ) (xs : List ℂ) :
    gap c k (x::xs) = (1-x) * gap c k xs + x * gap c (k-1) xs := by
  induction c generalizing k with
  | zero => exact pass_cons k x xs
  | succ c ih =>
    simp only [gap.eq_2,ih]
    ring

theorem gap_step (c k : ℕ) (x y : ℂ) (xs : List ℂ) :
    gap c k (x::xs) - gap c k (y::xs) = (x-y)*gap (c+1) k xs := by
  rw [gap_cons,gap_cons,gap.eq_2]
  ring

theorem gap_zero (c : ℕ) (xs : List ℂ) : gap (c+1) 0 xs = 0 := by
  rw [gap,Nat.zero_sub,sub_self]

theorem gap_one (c : ℕ) (xs : List ℂ) :
    gap (c+1) 1 xs = (-1:ℂ)^c * (1-pass 1 xs) := by
  induction c with
  | zero => simp [gap,pass]
  | succ c ih =>
    rw [gap.eq_2,show 1 - 1 = (0:ℕ) by rfl,gap_zero,ih,pow_succ]
    ring

theorem gap_abs (c k : ℕ) :
    ‖gap (c+1) (k+1) []‖ = (c.choose k : ℝ) := by
  have signed : ∀ a b, (-1:ℂ)^b * gap (a+1) (b+1) [] = (-1:ℂ)^a * (a.choose b : ℂ) := by
    intro a
    induction a with
    | zero =>
      intro b
      cases b with
      | zero => simp [gap,pass]
      | succ b => simp [gap,pass]
    | succ a ih =>
      intro b
      cases b with
      | zero =>
        simp [gap_one,pass]
      | succ b =>
        rw [gap.eq_2, Nat.succ_sub_one, Nat.choose_succ_succ,Nat.cast_add]
        rw [mul_sub,pow_succ (-1:ℂ) a]
        have v := ih b
        have u := ih (b+1)
        rw [pow_succ] at u
        rw [pow_succ]
        have e : (-1:ℂ)^b * (-1) * gap (a+1) (b+1) [] =
            -((-1:ℂ)^a * (a.choose b : ℂ)) := by rw [← v];ring
        rw [u,e]
        ring
  have h := congrArg (fun x : ℂ => ‖x‖) (signed c k)
  simpa only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast] using h

end Direct.Fan
