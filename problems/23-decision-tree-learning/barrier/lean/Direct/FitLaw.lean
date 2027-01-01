import Direct.FitCount
import Direct.FitPruneBase
import Direct.RepeatPruneCounts

/-!
# The comparison probability law

Use the minority label at the empty face once. On any smaller face
its mass is at least the mass of the new minority. The additive
allowance makes every face have positive weight.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fit
open Repetition Repetition.Cut Repetition.Prune

variable {I : Type} [DecidableEq I] [Fintype I] {α : ℚ} {D : ℕ}

theorem weight_pos (f : Input I → Bool) (ha : 0 < α) (F : Face I) :
    0 < weight f α F := add_pos_of_nonneg_of_pos (minority_nonneg _ _) ha

theorem mass_pos (f : Input I → Bool) (ha : 0 < α) (F : Face I) :
    0 < mass f α F := div_pos (weight_pos f ha F) (by positivity)

theorem mass_pin_le (f : Input I → Bool) (ha : 0 ≤ α) {F : Face I} {i : I}
    (free : F i = none) (a : Bool) : mass f α (pin F i a) ≤ mass f α F := by
  have step := weight_pin f α free
  have low := weight_nonneg f ha (pin F i false)
  have hi := weight_nonneg f ha (pin F i true)
  rw [mass,mass,width_pin free,pow_succ,div_le_iff₀ (by positivity),← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]
  cases a <;> linarith only [step,low,hi]

def witness (f : Input I → Bool) (α : ℚ) (b : Bool) (x : Input I) : ℚ :=
  (disagree (f x) b + α) / Fintype.card (Input I) / weight f α blank

theorem witness_mass (f : Input I → Bool) (α : ℚ) (b : Bool) (F : Face I) :
    Dense.mass (witness f α b) (Fits F) =
      (error f F (.leaf b) + α) / 2^width F / weight f α blank := by
  let c := fun x => disagree (f x) b + α
  have all : avg (fun x => c (write F x)) = error f F (.leaf b) + α := by
    simp only [c,avg_add,avg_const]
    rfl
  rw [← all,avg_write, mul_div_cancel_left₀ _ (by positivity)]
  rw [restrictedAvg, avg, ← sum_filter]
  unfold Dense.mass witness c
  simp only [div_eq_mul_inv,sum_mul]

theorem witness_law (f : Input I → Bool) (ha : 0 < α)
    (scale : 1 + α ≤ α * 2^(3*D)) :
    ∃ w, Dominates (mass f α) D w := by
  obtain ⟨b,hb⟩ := exists_minority f blank
  refine ⟨witness f α b, ?_, ?_, ?_, ?_⟩
  · intro x
    exact div_nonneg (div_nonneg (add_nonneg
      (by simp only [disagree]; split <;> norm_num) ha.le) (volume_pos I).le)
      (weight_pos _ ha _).le
  · have all : univ.filter (Fits (blank : Face I)) = univ := by
      ext
      simp [Fits,blank]
    have norm := witness_mass f α b blank
    rw [Dense.mass,all,width_blank,pow_zero,div_one,hb] at norm
    exact norm.trans (div_self (weight_pos f ha blank).ne')
  · intro x
    rw [witness,div_right_comm,div_mul_cancel₀ _ (volume_pos I).ne',
      div_le_iff₀ (weight_pos f ha _),mul_comm ((2:ℚ)^(3*D))]
    have up : disagree (f x) b ≤ 1 := by
      simp only [disagree]
      split <;> norm_num
    have low : α ≤ weight f α blank := le_add_of_nonneg_left (minority_nonneg _ _)
    exact ((add_le_add up (le_refl α)).trans scale).trans
      (mul_le_mul_of_nonneg_right low (by positivity))
  · intro F
    rw [mass_blank, witness_mass,div_mul_cancel₀ _ (weight_pos f ha blank).ne']
    exact div_le_div_of_nonneg_right (add_le_add (minority_le f F b) (le_refl α)) (by positivity)

end Direct.Fit
