import Direct.AnchorSum

/-! Boolean restrictions and their exact coefficient update. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

variable {I K : Type} [DecidableEq I] [Field K]

theorem determine (h : Finset I → K) (f : Map I K)
    (eq : ∀ X, ∑ U ∈ X.powerset, h U = f X) (S : Finset I) : cf f S = h S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have z := (inversion f S).trans (eq S).symm
    have me := mem_powerset.mpr (Subset.refl S)
    rw [← add_sum_erase _ _ me,← add_sum_erase _ h me] at z
    have e : ∑ X ∈ S.powerset.erase S, cf f X = ∑ X ∈ S.powerset.erase S, h X := by
      refine sum_congr rfl ?_
      intro U hu
      obtain ⟨ne,hU⟩ := mem_erase.mp hu
      exact ih U (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hU,ne⟩)
    rw [e] at z
    exact add_right_cancel z

theorem cut_coeff (f : Map I K) (d : ℕ) (U : Finset I) :
    cf (low d f) U = if U.card < d then cf f U else 0 :=
  determine (fun V => if V.card < d then cf f V else 0) _ (fun _ => rfl) _

def fixAt (E Y : Finset I) (f : Map I K) : Map I K :=
  fun X => f ((X \ E) ∪ (Y ∩ E))

omit [Field K] in
theorem at_input (f : Map I K) (E Y : Finset I) : fixAt E Y f Y = f Y := by
  unfold fixAt
  congr 1
  ext j
  simp only [mem_union,mem_sdiff,mem_inter]
  tauto

omit [Field K] in
theorem fix_empty (f : Map I K) (Y : Finset I) : fixAt ∅ Y f = f := by
  funext X
  simp [fixAt]

omit [Field K] in
theorem next {E : Finset I} {i : I} (miss : i ∉ E) (Y : Finset I) (f : Map I K) :
    fixAt (insert i E) Y f = pin (fixAt E Y f) i (decide (i ∈ Y)) := by
  funext X
  simp only [pin,fixAt,setBit,decide_eq_true_eq]
  congr 1
  ext j
  by_cases e : j = i
  · subst j
    by_cases h : i ∈ Y <;> simp [h,miss]
  by_cases h : i ∈ Y <;> simp [h,e]

theorem fixed_gone {f : Map I K} {U E Y : Finset I} (nz : cf (fixAt E Y f) U ≠ 0) :
    Disjoint U E := by
  apply disjoint_left.mpr
  intro i hi he
  have eq : pin (fixAt E Y f) i false = fixAt E Y f := by
    funext X
    simp only [pin,setBit,Bool.false_eq_true,if_false,fixAt]
    have h : X.erase i \ E = X \ E := by
      ext j
      by_cases e : j = i <;> simp [he,e]
    rw [h]
  apply nz
  simpa only [eq] using pin_in (f := fixAt E Y f) false hi

theorem update (f : Map I K) (Y : Finset I) {E U : Finset I} {i : I}
    (fresh : i ∉ E) (out : i ∉ U) :
    cf (fixAt (insert i E) Y f) U =
      cf (fixAt E Y f) U + if i ∈ Y then cf (fixAt E Y f) (insert i U) else 0 := by
  rw [next fresh,link _ out]
  by_cases bit : i ∈ Y
  · simp [bit]
  simp [bit,pin_out out]

end Direct.Anchor
