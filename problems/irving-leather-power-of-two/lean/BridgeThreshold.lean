import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Uniform quadratic certificate for the bridge step from eight to
sixteen. We allow rational counts and the listed payments in
each range. No enumeration over pairs of integral counts is needed. -/
namespace IrvingLeather.Bridge.Threshold
set_option maxHeartbeats 1200000

def Price (j p : ℚ) : Prop :=
  p = 0 ∨ (j ≤ 148 ∧ p = 8725) ∨ (j ≤ 215 ∧ p = 6544) ∨
  (j ≤ 226 ∧ p = 4259) ∨ (j ≤ 230 ∧ p = 3155) ∨ (j ≤ 236 ∧ p = 1654)

def Certificate (z h : ℚ) : Prop :=
  (0 ≤ z ∧ z ≤ 4*190112) ∧ 200*71824*h ≤ 14*z*(8*190112-z)

private lemma curve {z h : ℚ} (h0 : 0 ≤ h) (hu : h ≤ z+18250)
    (lo : 34*h ≤ 49*z) (hi : z ≤ 215472) : Certificate z h := by
  have zp : 0 ≤ z := by linarith
  refine ⟨⟨zp,by linarith⟩,?_⟩
  by_cases q : z ≤ 42000
  · linarith only [lo,zp,mul_nonneg zp (sub_nonneg.mpr q)]
  · have r : 42000 ≤ z := by linarith
    linarith only [hu,r,mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr r)]

private lemma square {x a : ℚ} (xp : 0 ≤ x) (xa : x ≤ a) : x^2 ≤ a^2 := by
  linarith only [mul_nonneg (sub_nonneg.mpr xa) (show 0 ≤ a+x by linarith)]

private lemma cross {x y : ℚ} (xp : 0 ≤ x) (yp : 0 ≤ y)
    (xh : x ≤ 268) (yh : y ≤ 268) : x^2+y^2-4*x*y ≤ 71824 := by
  rcases le_total y x with e|e
  · linarith only [square (sub_nonneg.mpr e) (show x-y ≤ 268 by linarith), mul_nonneg xp yp]
  · linarith only [square (sub_nonneg.mpr e) (show y-x ≤ 268 by linarith), mul_nonneg xp yp]

private lemma amounts {j p : ℚ} (hp : Price j p) :
    0 ≤ p ∧ p ≤ 8725 ∧ (p ≤ 6544 ∨ j ≤ 148) := by
  rcases hp with rfl|⟨a,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  all_goals norm_num
  exact a

private lemma paid {j p : ℚ} (jp : 0 ≤ j) (hp : Price j p) (ne : p ≠ 0) :
    2715*j^2+5644*p ≤ 162739760 := by
  rcases hp with e|⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  · exact (ne e).elim
  all_goals linarith only [square jp a]

theorem full {x y : ℚ} (xp : 0 ≤ x) (yp : 0 ≤ y) (xh : x ≤ 268) (yh : y ≤ 268) :
    Certificate (4*(71824-x*y)-((268^2-x^2)+(268^2-y^2)))
      ((268^2-x^2)+(268^2-y^2)) := by
  apply curve
  · linarith only [square xp xh,square yp yh]
  · linarith only [sq_nonneg (x-y)]
  · linarith only [square xp xh,square yp yh,sq_nonneg (x-y)]
  · linarith only [cross xp yp xh yh]

theorem one {x y p : ℚ} (xp : 0 ≤ x) (yp : 0 ≤ y)
    (xh : x ≤ 268) (yh : y ≤ 248) (hp : Price y p) :
    Certificate (4*(71824-x*y)-((268^2-x^2)+(248^2-y^2))-4*5360)
      ((268^2-x^2)+(248^2-y^2)+2*p) := by
  have h := amounts hp
  apply curve
  · linarith only [square xp xh,square yp yh,h.1]
  · linarith only [h.2.1,sq_nonneg (x-y)]
  · by_cases ep : p = 0
    · linarith only [ep,sq_nonneg (x-y-20),mul_nonneg xp (sub_nonneg.mpr xh),
        mul_nonneg yp (sub_nonneg.mpr yh),xh,yh]
    · linarith only [paid yp hp ep,sq_nonneg (83*x-98*y)]
  · linarith only [cross xp yp xh (show y ≤ 268 by linarith)]

theorem two {x y p q : ℚ} (xp : 0 ≤ x) (yp : 0 ≤ y)
    (xh : x ≤ 248) (yh : y ≤ 248) (hp : Price x p) (hq : Price y q) :
    Certificate (4*(71824-x*y)-((248^2-x^2)+(248^2-y^2))-4*5360)
      ((248^2-x^2)+(248^2-y^2)+2*p+2*q) := by
  obtain ⟨p0,p1,h⟩ := amounts hp
  obtain ⟨q0,q1,g⟩ := amounts hq
  apply curve
  · linarith only [square xp xh,square yp yh,p0,q0]
  · linarith only [p1,q1,sq_nonneg (x-y)]
  · rcases h with hi|hi
    · rcases g with gi|gi
      · linarith only [square xp xh,square yp yh,hi,gi,sq_nonneg (x-y)]
      · linarith only [square xp xh,square yp gi,p1,q1,sq_nonneg (x-y)]
    · linarith only [square xp hi,square yp yh,p1,q1,sq_nonneg (x-y)]
  · linarith only [cross xp yp (show x ≤ 268 by linarith) (show y ≤ 268 by linarith)]

#print axioms full
#print axioms one
#print axioms two
end IrvingLeather.Bridge.Threshold
