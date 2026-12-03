import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.LinearCombination

/-!
Replay with Lean 4.19.0 and mathlib v4.19.0
(commit c44e0c8ee63ca166450922a373c7409c5d26b00b).
Run `lake env lean /path/to/FourPortGluing.lean` in a project with the
pinned mathlib and the imported modules built.
-/

set_option autoImplicit false

namespace DegreeFourSlopes.FourPortGluing

variable {F : Type} [Field F]

/-- A join of slope h from the parent port (u,v) reaches the child
baseline y=b*x+c at abscissa x. -/
def Join (b c h u v x : F) : Prop :=
  b * x + c = v + h * (x - u)

theorem transverse_abscissa (b c h u v x : F) (hne : h ≠ b)
    (hj : Join b c h u v x) :
    x = (v - h * u - c) / (b - h) := by
  apply (eq_div_iff (sub_ne_zero.mpr hne.symm)).mpr
  unfold Join at hj
  linear_combination hj

theorem transverse_abscissa_mem (S : Subfield F) (b c h u v x : F)
    (hb : b ∈ S) (hc : c ∈ S) (hh : h ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hne : h ≠ b) (hj : Join b c h u v x) : x ∈ S := by
  rw [transverse_abscissa b c h u v x hne hj]
  exact S.div_mem (S.sub_mem (S.sub_mem hv (S.mul_mem hh hu)) hc) (S.sub_mem hb hh)

theorem parallel_intercept (b c u v x : F) (hj : Join b c b u v x) :
    c = v - b * u := by
  unfold Join at hj
  linear_combination hj

theorem parallel_intercept_mem (S : Subfield F) (b c u v x : F)
    (hb : b ∈ S) (hu : u ∈ S) (hv : v ∈ S) (hj : Join b c b u v x) :
    c ∈ S := by
  rw [parallel_intercept b c u v x hj]
  exact S.sub_mem hv (S.mul_mem hb hu)

private theorem distinct_lines_not_two_common_abscissae (p q b c u v : F)
    (hdiff : b ≠ p ∨ c ≠ q) (huv : u ≠ v)
    (hu : p * u + q = b * u + c) (hv : p * v + q = b * v + c) : False := by
  have hz : (p - b) * (u - v) = 0 := by linear_combination hu - hv
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr huv))
  have hi : q = c := by
    rw [hs] at hu
    exact add_left_cancel hu
  exact hdiff.elim (fun h => h hs.symm) (fun h => h hi.symm)

/-- When one join is parallel to the child baseline, its parent port
recovers the intercept. Every other join is transverse since the two
baselines are distinct and the parent abscissae are distinct. -/
theorem one_parallel_recovers_other_abscissae (S : Subfield F)
    (p q b c : F) (u h x : Fin 4 → F)
    (hDistinctLines : b ≠ p ∨ c ≠ q) (huInjective : Function.Injective u)
    (hb : b ∈ S) (hu : ∀ i, u i ∈ S) (hv : ∀ i, p * u i + q ∈ S)
    (hh : ∀ i, h i ∈ S) (hj : ∀ i, Join b c (h i) (u i) (p * u i + q) (x i))
    (e : Fin 4) (he : h e = b) : c ∈ S ∧ ∀ i, i ≠ e → x i ∈ S := by
  have hje : Join b c b (u e) (p * u e + q) (x e) := he ▸ hj e
  have hc := parallel_intercept_mem S b c _ _ _ hb (hu e) (hv e) hje
  refine ⟨hc, fun i hi => ?_⟩
  have hNotParallel : h i ≠ b := by
    intro hi'
    have hji : Join b c b (u i) (p * u i + q) (x i) := hi' ▸ hj i
    have hAtE := parallel_intercept b c (u e) (p * u e + q) (x e) hje
    have hAtI := parallel_intercept b c (u i) (p * u i + q) (x i) hji
    exact distinct_lines_not_two_common_abscissae p q b c (u i) (u e) hDistinctLines
      (fun huEq => hi (huInjective huEq)) (by linear_combination -hAtI)
      (by linear_combination -hAtE)
  exact transverse_abscissa_mem S b c (h i) (u i) (p * u i + q) (x i)
    hb hc (hh i) (hu i) (hv i) hNotParallel (hj i)

/-- In join order the child parameters are 0,t,1,z. Their ratios are
recovered in any field containing all four child abscissae. -/
theorem ratios_mem (S : Subfield F) (x : Fin 4 → F) (hx : ∀ i, x i ∈ S) :
    (x 1 - x 0) / (x 2 - x 0) ∈ S ∧
    (x 3 - x 0) / (x 2 - x 0) ∈ S :=
  ⟨S.div_mem (S.sub_mem (hx 1) (hx 0)) (S.sub_mem (hx 2) (hx 0)),
    S.div_mem (S.sub_mem (hx 3) (hx 0)) (S.sub_mem (hx 2) (hx 0))⟩

end DegreeFourSlopes.FourPortGluing

#print axioms DegreeFourSlopes.FourPortGluing.transverse_abscissa_mem
#print axioms DegreeFourSlopes.FourPortGluing.one_parallel_recovers_other_abscissae
#print axioms DegreeFourSlopes.FourPortGluing.ratios_mem
