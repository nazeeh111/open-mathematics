import Cubic.Induction
import Cubic.SpecPair
import Cubic.Spec
import Cubic.LowerPower
import Cubic.NormCore
import Cubic.BicGraph

/-! Combine the induction with the adjacent-pair estimate. -/
noncomputable section
namespace Cubic
open Finset

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  {E : Edges V} {W : Matrix S S ℝ} {μ : S → ℝ} {κ σ : Price S} {η : ℝ}

/-- The local wheel estimate with integral exponents. -/
theorem wheel_ninth (h : Normal W μ) :
    (∑ x, μ x * wheel W μ x)^9 ≤ K W μ ^ 8 :=
  wheel_pow_of_upper h (wheel_upper h)

/-- Conclusions for a normalized cubic model from the local moment bounds. -/
theorem cubic_normalized (h : Normal W μ) (hp : Prices κ μ)
    (hb : SingleBounds κ σ W μ η) (ht : TwoBound κ W μ η)
    (hfour : 1 ≤ η ^ 4 * κ μ μ 3 3 ^ 6)
    (hr : ProductRule (V ⊕ (V × V)) S) (h9 : (κ μ μ 3 3) ^ 9 = K W μ)
    (he : E.Simple) (h3 : E.CubicGraph) :
    (part E W (fun _ => μ)) ^ 6 ≤ (η ^ E.triangles.card) ^ 6 * (K W μ) ^ Fintype.card V := by
  apply homogeneous_bound h hp hb hr _ hfour h9 he h3
  exact fun hv hp' => two_step h hv hp hp' hb.discount ht

end Cubic
