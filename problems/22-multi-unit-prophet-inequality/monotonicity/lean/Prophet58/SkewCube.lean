import Prophet58.HeatOrder
import Mathlib.Data.Nat.Choose.Sum

/-! Conversion of a polynomial with integer coefficients to the products
of the unnormalized Bernstein basis on three unit intervals. -/
namespace Prophet58.Skew.Cube
open Finset Set

def liftCoeff (d i j : ℕ) : ℕ :=
  if i ≤ j then Nat.choose (d-i) (j-i) else 0

noncomputable def weight (d i : ℕ) (t : ℝ) := t^i*(1-t)^(d-i)

theorem weight_nonneg {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) (d i : ℕ) :
    0 ≤ weight d i x := mul_nonneg (pow_nonneg h.1 _) (pow_nonneg (sub_nonneg.mpr h.2) _)

theorem expand {i d : ℕ} (h : i ≤ d) (t : ℝ) :
    ∑ j ∈ range (d+1), (liftCoeff d i j:ℝ) * weight d j t = t^i := by
  have eq : d+1=i+(d-i+1) := by omega
  rw [eq,sum_range_add]
  have z : ∑ j ∈ range i, (liftCoeff d i j:ℝ)*weight d j t = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [liftCoeff,not_le.mpr (mem_range.mp hj)]
  rw [z,zero_add]
  calc
    _ = t^i * (t+(1-t))^(d-i) := by
      rw [add_pow,Finset.mul_sum]
      apply sum_congr rfl
      intro j hj
      simp only [liftCoeff,Nat.le_add_right,if_true,Nat.add_sub_cancel_left,weight,
        pow_add,show d-(i+j)=d-i-j by omega]
      ring
    _ = t^i := by simp

structure Term where
  a : ℤ
  i : ℕ
  j : ℕ
  k : ℕ

def fits (d e f : ℕ) (t : Term) : Bool := t.i ≤ d && t.j ≤ e && t.k ≤ f

def coeff (d e f l m n : ℕ) : List Term → ℤ
  | [] => 0
  | t::ts => t.a * liftCoeff d t.i l * liftCoeff e t.j m * liftCoeff f t.k n +
      coeff d e f l m n ts

noncomputable def eval (x y z : ℝ) : List Term → ℝ
  | [] => 0
  | t::ts => t.a*x^t.i*y^t.j*z^t.k+eval x y z ts

def ok (d e f : ℕ) (ts : List Term) : Bool :=
  ts.all (fits d e f) &&
    (List.range (d+1)).all fun l =>
    (List.range (e+1)).all fun m =>
    (List.range (f+1)).all fun n => decide (0 ≤ coeff d e f l m n ts)

variable {d e f : ℕ} {x y z : ℝ}

theorem monomial (t : Term) (h : fits d e f t = true) (x y z : ℝ) :
    ∑ l ∈ range (d+1), ∑ m ∈ range (e+1), ∑ n ∈ range (f+1),
      (t.a:ℝ) * liftCoeff d t.i l * liftCoeff e t.j m * liftCoeff f t.k n *
        weight d l x * weight e m y * weight f n z =
       (t.a:ℝ)*x^t.i*y^t.j*z^t.k := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
  conv_rhs => rw [show (t.a:ℝ)*x^t.i*y^t.j*z^t.k = (t.a:ℝ)*z^t.k*y^t.j*x^t.i by ring,
    ← expand h.1.1,← expand h.1.2,← expand h.2]
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  ring

theorem expansion (ts : List Term) (h : ts.all (fits d e f) = true) (x y z : ℝ) :
    ∑ l ∈ range (d+1), ∑ m ∈ range (e+1), ∑ n ∈ range (f+1),
      (coeff d e f l m n ts:ℝ) * weight d l x * weight e m y * weight f n z =
       eval x y z ts := by
  induction ts with
  | nil => simp [coeff,eval]
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    simp only [coeff,Int.cast_add,Int.cast_mul,Int.cast_natCast,
      add_mul,sum_add_distrib,eval]
    rw [monomial t h.1,ih h.2]

theorem sound {ts : List Term} (h : ok d e f ts = true)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ eval x y z ts := by
  rw [ok,Bool.and_eq_true] at h
  rw [← expansion ts h.1]
  have g := h.2
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at g
  refine Finset.sum_nonneg fun l hl => Finset.sum_nonneg fun m hm => Finset.sum_nonneg fun n hn => ?_
  have nn : 0 ≤ (coeff d e f l m n ts:ℝ) := by
    exact_mod_cast g l (mem_range.mp hl) m (mem_range.mp hm) n (mem_range.mp hn)
  exact mul_nonneg (mul_nonneg (mul_nonneg nn (weight_nonneg hx _ _))
    (weight_nonneg hy _ _)) (weight_nonneg hz _ _)

end Prophet58.Skew.Cube
