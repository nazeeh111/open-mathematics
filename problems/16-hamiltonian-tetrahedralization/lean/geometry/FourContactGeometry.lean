import Mathlib.Data.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set

/- Real-coordinate lemmas for the separating tetrahedron and the
   oriented sign calculations. No dependency on the finite tables. -/
namespace FourContactGeometry

/-- In the affine chart of a tetrahedron a proper supporting
    halfspace through the complementary edge has this form. -/
def Side (x y : ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧ 0 ≤ a*x + b*y

theorem not_two_neg {x y : ℝ} (h : Side x y) (hx : x < 0) (hy : y < 0) : False := by
  obtain ⟨a,b,ha,hb,hs,hxy⟩ := h
  rcases lt_or_eq_of_le ha with h | h
  · exact (not_lt_of_ge hxy) (add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg h hx) (mul_nonpos_of_nonneg_of_nonpos hb hy.le))
  · have hpos : 0 < b := by linarith
    exact (not_lt_of_ge hxy) (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos ha hx.le) (mul_neg_of_pos_of_neg hpos hy))

/-- A continuous arc in the four supporting halfspaces, with
    the indicated endpoint signs, meets the closed simplex. -/
theorem passage_hits_simplex (p q x y : ℝ → ℝ)
    (hp : ContinuousOn p (Icc 0 1)) (hq : ContinuousOn q (Icc 0 1))
    (hx : ContinuousOn x (Icc 0 1)) (hy : ContinuousOn y (Icc 0 1))
    (chart : ∀ t ∈ Icc (0:ℝ) 1, p t + q t + x t + y t = 1)
    (walls : ∀ t ∈ Icc (0:ℝ) 1,
      Side (p t) (x t) ∧ Side (p t) (y t) ∧ Side (q t) (x t) ∧ Side (q t) (y t))
    (left : 0 ≤ p 0 ∧ 0 ≤ q 0) (right : 0 ≤ x 1 ∧ 0 ≤ y 1) :
    ∃ t ∈ Icc (0:ℝ) 1, 0 ≤ p t ∧ 0 ≤ q t ∧ 0 ≤ x t ∧ 0 ≤ y t ∧
      p t + q t + x t + y t = 1 := by
  have hl : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hr : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  by_cases h0 : 0 ≤ min (x 0) (y 0)
  · exact ⟨0,hl,left.1,left.2,(le_min_iff.mp h0).1,(le_min_iff.mp h0).2,chart 0 hl⟩
  by_cases h1 : 0 ≤ min (p 1) (q 1)
  · exact ⟨1,hr,(le_min_iff.mp h1).1,(le_min_iff.mp h1).2,right.1,right.2,chart 1 hr⟩
  let f : ℝ → ℝ := fun t => min (p t) (q t) - min (x t) (y t)
  have hc : ContinuousOn f (Icc 0 1) :=
    (continuous_min.comp_continuousOn (hp.prodMk hq)).sub
      (continuous_min.comp_continuousOn (hx.prodMk hy))
  have hf0 : 0 ≤ f 0 := sub_nonneg.mpr
    (le_trans (le_of_not_ge h0) (le_min left.1 left.2))
  have hf1 : f 1 ≤ 0 := sub_nonpos.mpr
    (le_trans (le_of_not_ge h1) (le_min right.1 right.2))
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc' zero_le_one hc ⟨hf1,hf0⟩
  have hmin : min (p t) (q t) = min (x t) (y t) := sub_eq_zero.mp heq
  have hge : 0 ≤ min (p t) (q t) := by
    by_contra hbad
    have h := lt_of_not_ge hbad
    have h' : min (x t) (y t) < 0 := hmin ▸ h
    obtain ⟨px,py,qx,qy⟩ := walls t ht
    rcases min_lt_iff.mp h with h|h <;> rcases min_lt_iff.mp h' with k|k
    · exact not_two_neg px h k
    · exact not_two_neg py h k
    · exact not_two_neg qx h k
    · exact not_two_neg qy h k
  obtain ⟨u,v⟩ := le_min_iff.mp hge
  rw [hmin] at hge
  exact ⟨t,ht,u,v,(le_min_iff.mp hge).1,(le_min_iff.mp hge).2,chart t ht⟩

/-- Positive coefficients for the two triangle constraints
    are feasible precisely under the weak determinant condition. -/
theorem intersection_iff (A C B E : ℝ) (hA : 0 < A) (hC : 0 < C)
    (hB : 0 < B) :
    (∃ s t : ℝ, 0 < s ∧ 0 < t ∧ t*B ≤ s*A ∧ s*C ≤ t*E) ↔ 0 ≤ A*E - C*B := by
  constructor
  · rintro ⟨s,t,_,ht,l,r⟩
    apply sub_nonneg.mpr
    apply le_of_mul_le_mul_left _ ht
    calc
      t*(C*B) = (t*B)*C := by ring
      _ ≤ (s*A)*C := mul_le_mul_of_nonneg_right l hC.le
      _ = (s*C)*A := by ring
      _ ≤ (t*E)*A := mul_le_mul_of_nonneg_right r hA.le
      _ = t*(A*E) := by ring
  · intro h
    exact ⟨B,A,hB,hA,(mul_comm A B).le,by rw [mul_comm B C]; exact sub_nonneg.mp h⟩

/-- Sign of D at a pair of final cross-edge endpoints. -/
theorem terminal_sign (a b c e p q k : ℝ)
    (ha : 0 < a) (hb : b ≤ 0) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hq : 0 ≤ q) (hk : 0 < k) :
    (p*a + q*b)*c - (k + p*c + q*e)*a < 0 := by
  have i := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hq hb) hc
  have j := mul_nonneg (mul_nonneg hq he) ha.le
  have l := mul_pos hk ha
  linarith only [i,j,l]

/-- The remaining strict minor in the seven-vertex replacement. -/
theorem extra_minor (A C B E α β ε : ℝ)
    (hA : 0 < A) (hC : 0 < C) (hB : 0 < B) (hE : 0 < E)
    (hα : 0 ≤ α) (hβ : 0 < β) (hε : 0 < ε) (h : A*E < C*B) :
    0 < ε*(A+B) - β*(A*E-C*B) + α*(C+E) := by
  have a := mul_pos hε (add_pos hA hB)
  have b := mul_neg_of_pos_of_neg hβ (sub_neg.mpr h)
  have c := mul_nonneg hα (add_pos hC hE).le
  linarith only [a,b,c]

theorem pluecker (a b c d e f g h : ℝ) :
    (a*d-b*c)*(e*h-f*g) + (a*f-b*e)*(g*d-h*c) +
      (a*h-b*g)*(c*f-d*e) = 0 := by ring

#print axioms passage_hits_simplex
#print axioms intersection_iff
#print axioms terminal_sign
#print axioms extra_minor
#print axioms pluecker
end FourContactGeometry
