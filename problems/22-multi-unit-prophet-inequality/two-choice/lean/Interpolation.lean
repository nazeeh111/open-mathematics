import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
An adjacent inequality for every nonnegative weighted finite law with
a possible escaped mean. The complete Bellman trajectories and the
propagated loss are defined recursively, for all numbers of slots.
There are no hypotheses asserting a comparison of optimal policies or
of their values. The theorem concerns the online component of the ratio.
-/

namespace Prophet58.Online
open Finset
noncomputable section

structure Law (m : ℕ) where
  x : Fin m → ℝ
  w : Fin m → ℝ
  c : ℝ
  x0 : ∀ i, 0 ≤ x i
  w0 : ∀ i, 0 ≤ w i
  total : ∑ i, w i ≤ 1
  c0 : 0 ≤ c

variable {m : ℕ} (L : Law m)

def call (u : ℝ) := L.c + ∑ i, L.w i * max (L.x i-u) 0
def prob (u : ℝ) := ∑ i, if u ≤ L.x i then L.w i else 0

theorem prob_mem (u : ℝ) : 0 ≤ prob L u ∧ prob L u ≤ 1 := by
  constructor
  · exact sum_nonneg fun i _ => by split <;> simp [L.w0]
  · apply le_trans _ L.total
    apply sum_le_sum
    intro i _
    split <;> simp [L.w0]

theorem call_nonneg (u : ℝ) : 0 ≤ call L u :=
  add_nonneg L.c0 (sum_nonneg fun i _ => mul_nonneg (L.w0 i) (le_max_right _ _))

/-- The deterministic upper cutoff supports the call at u. -/
theorem support (u v : ℝ) :
    call L u + prob L u * (u-v) ≤ call L v := by
  unfold call prob
  rw [add_assoc, sum_mul, ← sum_add_distrib]
  apply add_le_add_left
  apply sum_le_sum
  intro i _
  split
  next h =>
    rw [max_eq_left (sub_nonneg.mpr h), ← mul_add, sub_add_sub_cancel]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (L.w0 i)
  next h =>
    rw [max_eq_right (sub_nonpos.mpr (not_le.mp h).le), zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (L.w0 i)

theorem call_anti {u v : ℝ} (huv : u ≤ v) : call L v ≤ call L u := by
  have h := mul_nonneg (prob_mem L v).1 (sub_nonneg.mpr huv)
  linarith only [h,support L v u]

theorem slope_bound {u v : ℝ} (huv : u ≤ v) : u + call L u ≤ v + call L v := by
  have h := mul_le_mul_of_nonneg_right (prob_mem L u).2 (sub_nonneg.mpr huv)
  linarith only [h,support L u v]

theorem chord (u v t : ℝ) (ht : 0 ≤ t) (h1 : t ≤ 1) :
    call L ((1-t)*u+t*v) ≤ (1-t)*call L u + t*call L v := by
  let z := (1-t)*u+t*v
  have a := mul_le_mul_of_nonneg_left (support L z u) (sub_nonneg.mpr h1)
  have b := mul_le_mul_of_nonneg_left (support L z v) ht
  unfold z at a b
  linarith only [a,b]

/-- Retention b scales the call including escape. Missing weight gives
a zero offer. j is the number of slots, i the number of observations. -/
def value (b : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | i+1 => fun j => match j with
    | 0 => 0
    | k+1 => value b i (k+1) +
        b * call L (value b i (k+1) - value b i k)

def price (b : ℝ) (i j : ℕ) := value L b i (j+1) - value L b i j
def inc (i j : ℕ) := call L (price L 1 i j)

@[simp] theorem zero_slots (b : ℝ) (i : ℕ) : value L b i 0 = 0 := by
  cases i <;> rfl

theorem step (b : ℝ) (i j : ℕ) :
    value L b (i+1) (j+1) = value L b i (j+1) + b * call L (price L b i j) := by
  rfl

theorem price_zero (i : ℕ) :
    price L 1 (i+1) 0 = price L 1 i 0 + inc L i 0 := by
  unfold inc price
  rw [step,one_mul]
  simp only [price,zero_slots,sub_zero]

theorem price_step (i j : ℕ) :
    price L 1 (i+1) (j+1) =
      price L 1 i (j+1) + inc L i (j+1) - inc L i j := by
  unfold inc price
  rw [step,step]
  unfold price
  ring

theorem order (i : ℕ) : ∀ j, price L 1 i (j+1) ≤ price L 1 i j := by
  induction i with
  | zero =>
    intro j
    simp [price,value]
  | succ i ih =>
    intro j
    have a : price L 1 (i+1) (j+1) ≤ price L 1 i j := by
      rw [price_step]
      unfold inc
      linarith only [slope_bound L (ih j)]
    apply le_trans a
    cases j with
    | zero =>
      rw [price_zero]
      exact le_add_of_nonneg_right (call_nonneg L _)
    | succ j =>
      rw [price_step]
      unfold inc
      linarith only [call_anti L (ih j)]

theorem price_increases (i j : ℕ) : price L 1 i j ≤ price L 1 (i+1) j := by
  cases j with
  | zero =>
    rw [price_zero]
    exact le_add_of_nonneg_right (call_nonneg L _)
  | succ j =>
    rw [price_step]
    unfold inc
    linarith only [call_anti L (order L i j)]

theorem drops (i j : ℕ) : 0 ≤ inc L (i-1) j - inc L i j := by
  cases i with
  | zero => exact sub_nonneg.mpr le_rfl
  | succ i => exact sub_nonneg.mpr (call_anti L (price_increases L i j))

def interp (a : ℝ) (i j : ℕ) :=
   (1-(i:ℝ)*a)*value L 1 i j + (i:ℝ)*a*value L 1 (i-1) j

theorem interp_step (a : ℝ) (i j : ℕ) :
    interp L a i (j+1) = value L 1 i (j+1) - (i:ℝ)*a*inc L (i-1) j := by
  cases i with
  | zero => simp [interp]
  | succ i =>
    unfold interp inc
    rw [step]
    simp only [Nat.succ_sub_one]
    ring

theorem residual (a : ℝ) (i j : ℕ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (ht : (i:ℝ)*a ≤ 1) :
    (i:ℝ)*a^2*(inc L (i-1) j - inc L i j) ≤
    interp L a (i+1) (j+1) - interp L a i (j+1) -
    (1-a)*call L (interp L a i (j+1) - interp L a i j) := by
  have q := chord L (price L 1 i j) (price L 1 (i-1) j) ((i:ℝ)*a)
    (mul_nonneg (Nat.cast_nonneg i) ha) ht
  have mix : (1-(i:ℝ)*a)*price L 1 i j + (i:ℝ)*a*price L 1 (i-1) j =
      interp L a i (j+1) - interp L a i j := by unfold price interp; ring
  rw [mix] at q
  have q' := mul_le_mul_of_nonneg_left q (sub_nonneg.mpr ha1)
  have r := interp_step L a (i+1) j
  rw [Nat.cast_succ, Nat.succ_sub_one, step] at r
  have u := interp_step L a i j
  unfold inc at r u ⊢
  linarith only [q',r,u]

def rate (a : ℝ) (i j : ℕ) := (1-a)*prob L (price L (1-a) i j)

def loss (a : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | i+1 => fun j => match j with
    | 0 => 0
    | k+1 => (1-rate L a i k)*loss a i (k+1) + rate L a i k*loss a i k +
             (i:ℝ)*a^2*(inc L (i-1) k - inc L i k)

theorem rate_mem (a : ℝ) (i j : ℕ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ rate L a i j ∧ rate L a i j ≤ 1 := by
  exact ⟨mul_nonneg (sub_nonneg.mpr ha1) (prob_mem L _).1,
    mul_le_one₀ (by linarith) (prob_mem L _).1 (prob_mem L _).2⟩

theorem loss_nonneg (a : ℝ) (i : ℕ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ j, 0 ≤ loss L a i j := by
  induction i with
  | zero => intro j; exact le_rfl
  | succ i ih =>
    intro j
    cases j with
    | zero => exact le_rfl
    | succ j =>
      obtain ⟨p0,p1⟩ := rate_mem L a i j ha ha1
      exact add_nonneg
        (add_nonneg (mul_nonneg (sub_nonneg.mpr p1) (ih (j+1))) (mul_nonneg p0 (ih j)))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg i) (sq_nonneg a)) (drops L i j))

theorem global (a : ℝ) (i : ℕ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : (i:ℝ)*a ≤ 1) :
    ∀ j, loss L a i j ≤ interp L a i j - value L (1-a) i j := by
  induction i with
  | zero => intro j; simp [interp,loss,value]
  | succ i ih =>
    rw [Nat.cast_succ] at ht
    have ht' : (i:ℝ)*a ≤ 1 := by linarith
    intro j
    cases j with
    | zero => simp [loss,interp]
    | succ j =>
      obtain ⟨p0,p1⟩ := rate_mem L a i j ha ha1
      have x := mul_le_mul_of_nonneg_left (ih ht' (j+1)) (sub_nonneg.mpr p1)
      have y := mul_le_mul_of_nonneg_left (ih ht' j) p0
      have z := mul_le_mul_of_nonneg_left (support L (price L (1-a) i j)
        (interp L a i (j+1) - interp L a i j)) (sub_nonneg.mpr ha1)
      have b := residual L a i j ha ha1 ht'
      rw [step]
      change (1-rate L a i j)*loss L a i (j+1) + rate L a i j*loss L a i j +
         (i:ℝ)*a^2*(inc L (i-1) j - inc L i j) ≤ _
      unfold rate at x y ⊢
      unfold price at x y z ⊢
      linarith only [x,y,z,b]

/-- A loss bound between consecutive deterministic horizons for an
arbitrary finite weighted law at every capacity. -/
theorem adjacent (n k : ℕ) :
    let a := 1/((n:ℝ)+1)
    0 ≤ loss L a (n+1) k ∧
    loss L a (n+1) k ≤ value L 1 n k - value L (1-a) (n+1) k := by
  let a := 1/((n:ℝ)+1)
  have h : 0 < (n:ℝ)+1 := by positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have h1 : a ≤ 1 := (div_le_one h).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have he : (↑(n+1:ℕ):ℝ)*a = 1 := by
    rw [Nat.cast_succ]
    exact mul_one_div_cancel h.ne'
  have q := global L a (n+1) ha h1 he.le k
  have endpt : interp L a (n+1) k = value L 1 n k := by
    unfold interp
    rw [he,Nat.succ_sub_one]
    ring
  rw [endpt] at q
  exact ⟨loss_nonneg L a (n+1) ha h1 k,q⟩

#print axioms adjacent
end
end Prophet58.Online

