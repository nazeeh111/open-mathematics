import Mathlib.Algebra.Ring.Regular
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

/-! Splitting a norm in a decomposition monoid with two involutions.
Here q conjugates the coefficients and r reverses exponents. -/
namespace GolaySkew
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem split_norm {A : Type*} [CommRing A] [IsDomain A] [DecompositionMonoid A]
    (q r : A →+* A) (qq : ∀ a, q (q a) = a) (rr : ∀ a, r (r a) = a)
    {l g : A} (qg : q g = g) (rl : r l = q l)
    (equal : l*q l=g*r g) (cop : IsRelPrime l (q l)) :
    ∃ a : A, Associated (a*q a) g ∧ Associated (a*r (q a)) l := by
  have gz : g ∣ l*q l := by rw [equal]; exact dvd_mul_right _ _
  obtain ⟨a,b,ha,hb,hab⟩:=exists_dvd_and_dvd_of_dvd_mul gz
  have qab : g=q a * q b := by rw [←map_mul,←hab,qg]
  have qa : q a ∣ q l := map_dvd q ha
  have qb : q b ∣ l := by simpa only [qq] using map_dvd q hb
  have ra : r (q a) ∣ l := by
    have t:=map_dvd r qa
    rwa [←rl,rr] at t
  have rb : r (q b) ∣ q l := by rw [←rl]; exact map_dvd r qb
  have ba : Associated (q a) b := by
    apply associated_of_dvd_dvd (M:=A)
    · apply ((cop.symm.of_dvd_left qa).of_dvd_right ha).dvd_of_dvd_mul_left
      rw [←hab,qab]
      exact dvd_mul_right _ _
    · apply ((cop.symm.of_dvd_left hb).of_dvd_right qb).dvd_of_dvd_mul_right
      rw [←qab,hab]
      exact dvd_mul_left _ _
  have f : l*q l=(a*r (q a))*(b*r (q b)) := by
    rw [equal]
    calc
      _ = (a*b)*r (q a*q b) := congrArg₂ (· * ·) hab (congrArg r qab)
      _ = _ := by rw [map_mul]; ring
  refine ⟨a,?_,associated_of_dvd_dvd (M:=A) ?_ ?_⟩
  · rw [hab]
    exact Associated.mul_left a ba
  · apply ((cop.of_dvd_left ha).mul_left (cop.of_dvd_left ra)).dvd_of_dvd_mul_right
    rw [f]
    exact dvd_mul_right _ _
  · apply ((cop.of_dvd_right hb).mul_right (cop.of_dvd_right rb)).dvd_of_dvd_mul_right
    rw [←f]
    exact dvd_mul_right _ _

#print axioms split_norm
end GolaySkew
