import Std

/-!
All graph data are inputs. Degree bounds are supplied through the irregular
Moore estimates proved in the text. This file proves the implications between
the integer inequalities, including the last unicyclic and tree cases.
-/

namespace Quartic.Small

/-- An upper bound for x and a lower bound for the first neighbourhood.
    The parameter D denotes ten times the degree threshold. -/
def Stage (x p b D : Nat) : Prop :=
  3982*x < 100*(D*x) + 2000*p + 20000 ∧
  50*p ≤ D*b+270 ∧
  10*b+20*x < 110+D*x

theorem stageAt (x p b t eps e e₁ D : Nat)
    (contacts : eps ≤ 1) (limit : t ≤ 10)
    (smallCut : 3982*x < 2000*e+2000*p+2000*t)
    (ball : 5*p ≤ 2*e₁ + 7*eps + 2*t)
    (fringe : b+2*x ≤ t+eps+2*e)
    (degree : 20*e < D*x) (inside : 20*e₁ ≤ D*b) :
    Stage x p b D := by
  unfold Stage
  omega

theorem startingOrder (x p : Nat) (small : 232*x < 2000*p+20000)
    (cap : p ≤ 174)
    (a : x < 1656 → 542*x < 2000*p+20000)
    (b : x < 680 → 882*x < 2000*p+20000)
    (c : x < 418 → 982*x < 2000*p+20000) : x < 375 := by omega

theorem firstDrop (x p b : Nat) (data : Stage x p b 29)
    (incident : 52 < p → 51*b < 29*x+20*p+200) :
    p ≤ 84 ∧ x < 175 := by
  unfold Stage at data
  omega

theorem step27 (x p b : Nat) (h : Stage x p b 27) :
    p ≤ 42 ∧ x < 82 := by unfold Stage at h; omega

theorem step25 (x p b : Nat) (h : Stage x p b 25) :
    p ≤ 21 ∧ x < 42 := by unfold Stage at h; omega

theorem step23 (x p b : Nat) (h : Stage x p b 23) :
    p ≤ 14 ∧ x < 29 := by unfold Stage at h; omega

theorem step22 (x p b : Nat) (h : Stage x p b 22) :
    p ≤ 12 ∧ x < 25 := by unfold Stage at h; omega

theorem cascade (x p b : Nat) (start : x < 375)
    (first : x < 375 → Stage x p b 29 ∧ (52 < p → 51*b < 29*x+20*p+200))
    (r27 : x < 175 → Stage x p b 27)
    (r25 : x < 82 → Stage x p b 25)
    (r23 : x < 42 → Stage x p b 23)
    (r22 : x < 29 → Stage x p b 22) :
    p ≤ 12 ∧ x < 25 := by
  obtain ⟨a,c⟩ := first start
  have h := firstDrop x p b a c
  have u := step27 x p b (r27 h.2)
  have v := step25 x p b (r25 u.2)
  have w := step23 x p b (r23 v.2)
  exact step22 x p b (r22 w.2)

theorem rankOne (x p b r t : Nat) (size : x < 25)
    (cyclic : 1 ≤ r) (degree : 100*r < 8*x+100)
    (exits : t ≤ 10) (ball : b+2 ≤ t+1+2*r)
    (few : b ≤ 13 → 5*p ≤ 2*b+27)
    (cut : 1982*x+2000 < 2000*p+2000*t+2000*r)
    (last : x ≤ 21 → 21*r < x+21) : r = 1 := by omega

theorem unicycle (x p t eps : Nat) (size : 16 ≤ x) (upper : x ≤ 21)
    (cut : 1982*x < 2000*p+2000*t)
    (graph : 5*p+2 ≤ 4*t+9*eps)
    (limit : t ≤ 10) (repeatBound : eps ≤ 1) :
    6 < t ∧ p ≤ t ∧ (eps = 0 → p+2 ≤ t ∧ p ≤ 7) := by omega

theorem tree (p t eps spare : Nat) (charge : p+2+spare = t+2*eps)
    (limit : t ≤ 10) (repeatBound : eps ≤ 1)
    (connected : eps = 0 → 3 ≤ p → spare = 0 → False) :
    p ≤ t ∧ (eps = 0 → p+2 ≤ t ∧ p ≤ 7) := by
  refine ⟨by omega, fun h => ⟨by omega, ?_⟩⟩
  by_cases z : p ≤ 7
  · exact z
  · exact False.elim (connected h (by omega) (by omega))

theorem extendsOutside (p t eps spare : Nat)
    (charge : p+2+spare = t+2*eps)
    (depth : 1+2*eps ≤ spare) : p+3 ≤ t := by omega

theorem treeOrder (x p t : Nat) (cut : 1982*x+2000 < 2000*p+2000*t)
    (bound : p ≤ t) (small : t ≤ 6) :
    x+1 ≤ p+t := by omega

theorem secondBall (p x : Nat) (many : 175 ≤ p)
    (growth : 9*p ≤ x+52) (budget : 249*x < 2000*p+20000) : False := by omega

theorem retainedEdges (p b e h : Nat)
    (vertices : 9*p ≤ b+52)
    (inside : 2*h + p ≤ 2*b)
    (sum : 4*b ≤ e+h+p+10) :
    53*p ≤ 2*e+332 := by omega

theorem retainedDegree (p e v : Nat)
    (many : 268 < p) (lower : 53*p ≤ 2*e+332)
    (boundary : 4*v ≤ 2*e+10*p+486) :
    308*v < 200*e ∧ (600 < p → 33*v < 20*e) := by omega

end Quartic.Small
