import Profile

/-! The transfer needs the learner guarantee only on the particular
target built with the chosen packing. -/

open Finset UniformBarrier UniformBarrier.Validation
open Profile Profile.Private
open scoped Classical
namespace CheckProfile

set_option synthInstance.maxSize 8000
set_option maxHeartbeats 2000000

theorem accepted {I : Type} [Fintype I] [DecidableEq I]
    {h m : ℕ} (f : Input I → Bool)
    (bits : Fintype.card I + 2 ≤ q h) (hm : 0 < m) (wide : 64*m ≤ q h)
    (budget : ∃ t : DT I, 2*t.leaves ≤ q h ∧ ∀ x, t.run x = f x) :
    Fintype.card (Cube I h) = q h ^ 3 ∧ Nonempty (Packing I h) ∧
    ∀ e : Packing I h,
      2 * (univ.filter fun x => extended f e x = true).card = Fintype.card (Input (Cube I h)) ∧
      (∃ t : DT (Cube I h), t.leaves ≤ q h ^ 3 ∧ ∀ x, t.run x = extended f e x) ∧
      ∀ k : ℕ, ∀ L : Fin (2^k) → DT (Cube I h),
        (2 * Fintype.card (Fin (2^k)) ≤ 3 * (univ.filter fun a =>
          q h ^ 3 * errors (extended f e) (L a) ≤ Fintype.card (Input (Cube I h))).card) →
        47 * Fintype.card (TrialTape I h m k × TrialTape I h m k) ≤
          64 * (univ.filter fun z : TrialTape I h m k × TrialTape I h m k =>
            m * errors f (selectTree f (fun a => decode (L a)) z)
              ≤ Fintype.card (Input I)).card :=
  cubic f bits hm wide budget

#print axioms accepted
#print axioms Profile.Private.cubic
#print axioms Profile.Private.size
#print axioms Profile.Private.slots
#print axioms Profile.Private.fair
#print axioms Profile.lift_small
#print axioms Profile.lift_balanced
#print axioms Profile.conditional_error
#print axioms Profile.decode_two
#print axioms Profile.choose_two
#print axioms Profile.decode_size

example : 3 * 47 ≥ 2 * 64 := by decide
end CheckProfile
