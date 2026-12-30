import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Majority of three in the ±1 encoding. The mean after conditioning on
a transcript need not be a sign. All finite averages may use rational data. -/
namespace CubeTree.Amplify
open Finset

def maj (x y z : ℚ) := (x + y + z - x*y*z)/2

def iter (v : ℚ) := (3*v+v^3)/4

/-- First condition on two independent inputs. A centered third input
kills the mixed term in the square of the new conditional mean. -/
theorem integrate {I : Type} (s : Finset I) (p f : I → ℚ) (x y : ℚ)
    (unit : (∑ i ∈ s, p i) = 1)
    (centered : (∑ i ∈ s, p i*f i) = 0) :
    (∑ i ∈ s, p i*(maj x y (f i))^2) =
      ((x+y)^2 + (1-x*y)^2 * (∑ i ∈ s, p i*(f i)^2))/4 := by
  have calcOne : (∑ i ∈ s, p i*(maj x y (f i))^2) =
      ∑ i ∈ s, (p i*((x+y)^2/4) + (p i*f i)*((x+y)*(1-x*y)/2) +
        p i*(f i)^2*((1-x*y)^2/4)) := by
    apply sum_congr rfl
    intro i _
    unfold maj
    ring
  rw [calcOne, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul,
    ← sum_mul, unit, centered]
  ring

theorem second {I : Type} (s : Finset I) (p f : I → ℚ) (x v : ℚ)
    (unit : (∑ i ∈ s, p i) = 1)
    (centered : (∑ i ∈ s, p i*f i) = 0) :
    (∑ i ∈ s, p i*(((x+f i)^2 + (1-x*f i)^2*v)/4)) =
      (x^2 + v + (1+x^2*v)*(∑ i ∈ s, p i*(f i)^2))/4 := by
  have calcOne : (∑ i ∈ s, p i*(((x+f i)^2 + (1-x*f i)^2*v)/4)) =
      ∑ i ∈ s, (p i*((x^2+v)/4) + (p i*f i)*(x*(1-v)/2) +
        p i*(f i)^2*((1+x^2*v)/4)) := by
    apply sum_congr rfl
    intro i _
    ring
  rw [calcOne, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul,
    ← sum_mul, unit, centered]
  ring

theorem third {I : Type} (s : Finset I) (p f : I → ℚ) (v w : ℚ)
    (unit : (∑ i ∈ s, p i) = 1) :
    (∑ i ∈ s, p i*((f i^2 + v + (1+f i^2*v)*w)/4)) =
      ((∑ i ∈ s, p i*(f i)^2) + w + v + (∑ i ∈ s, p i*(f i)^2)*w*v)/4 := by
  have linear : (∑ i ∈ s, p i*((f i^2 + v + (1+f i^2*v)*w)/4)) =
      ∑ i ∈ s, (p i*((v+w)/4) + p i*(f i)^2*((1+v*w)/4)) := by
    apply sum_congr rfl
    intro i _
    ring
  rw [linear, sum_add_distrib, ← sum_mul, ← sum_mul, unit]
  ring

/-- Three independent centered finite experiments, including different laws. -/
theorem combine {I J K : Type} (s : Finset I) (t : Finset J) (u : Finset K)
    (p f : I → ℚ) (q g : J → ℚ) (r h : K → ℚ)
    (a : (∑ i ∈ s, p i) = 1) (b : (∑ j ∈ t, q j) = 1) (c : (∑ k ∈ u, r k) = 1)
    (y : (∑ j ∈ t, q j*g j) = 0) (z : (∑ k ∈ u, r k*h k) = 0) :
    (∑ i ∈ s, p i * ∑ j ∈ t, q j * ∑ k ∈ u, r k*(maj (f i) (g j) (h k))^2) =
      ((∑ i ∈ s, p i*(f i)^2) + (∑ j ∈ t, q j*(g j)^2) +
       (∑ k ∈ u, r k*(h k)^2) +
       (∑ i ∈ s, p i*(f i)^2) * (∑ j ∈ t, q j*(g j)^2) * (∑ k ∈ u, r k*(h k)^2))/4 := by
  simp_rw [fun x y => integrate u r h x y c z,
    fun x => second t q g x (∑ k ∈ u, r k*(h k)^2) b y]
  exact third s p f _ _ a

theorem cap {x y z v : ℚ} (a : 0 ≤ x) (b : 0 ≤ y) (c : 0 ≤ z)
    (d : x ≤ v) (e : y ≤ v) (g : z ≤ v) :
    (x+y+z+x*y*z)/4 ≤ iter v := by
  have nv := a.trans d
  have u := mul_le_mul d e b nv
  have t := mul_le_mul u g c (mul_nonneg nv nv)
  unfold iter
  nlinarith

theorem amplify {v : ℚ} (lo : 1/2 ≤ v) (hi : v ≤ 1) :
    19*(1-v) ≤ 16*(1-iter v) := by
  have a : 0 ≤ 4*v^2 + 4*v - 3 := by nlinarith
  unfold iter
  nlinarith [mul_nonneg a (sub_nonneg.mpr hi)]

theorem contract {v : ℚ} (lo : 0 ≤ v) (hi : v ≤ 1/2) :
    16*iter v ≤ 13*v := by
  have a : 0 ≤ 1-4*v^2 := by nlinarith
  unfold iter
  nlinarith [mul_nonneg a lo]

theorem error {rho v acc err : ℚ} (positive : 0 ≤ rho)
    (mom : v ≤ rho^2) (corr : acc^2 ≤ v)
    (gain : 1-2*err ≤ acc) :
    (1-rho)/2 ≤ err := by
  have q : acc ≤ rho := by nlinarith
  linarith

end CubeTree.Amplify
