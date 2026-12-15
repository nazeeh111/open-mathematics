import Profile.Private

/-! The cubic address embedding for unrestricted ordinary trees,
including arbitrary repeated-coordinate queries in the learned tree.
The analytic distance guarantees are separate paper results. -/

open Finset UniformBarrier UniformBarrier.Validation
open scoped Classical
noncomputable section

namespace Profile.Private

set_option synthInstance.maxSize 8000
set_option maxHeartbeats 1800000

variable {I : Type} [Fintype I] [DecidableEq I] {h m : ℕ}

abbrev Packing (I : Type) [Fintype I] (h : ℕ) :=
  (Input (Address h) × Wire h) ↪ Spare I h

abbrev TrialTape (I : Type) [Fintype I] (h m k : ℕ) :=
  Tape (Fin (2^k)) (Freeze (Spare I h)) I m

def extended (f : Input I → Bool) (e : Packing I h) :=
  Profile.lift f (fill e)

/-- A packing of disjoint private selectors exists. Every such
packing gives a balanced q³-bit target with at most q³ leaves.
Two calls to a learner meeting its promise on such targets, then
4m fresh validation labels per call, suffice at error 1/m. -/
theorem cubic (f : Input I → Bool)
    (bits : Fintype.card I + 2 ≤ q h) (hm : 0 < m) (wide : 64*m ≤ q h)
    (small : ∃ t : DT I, 2*t.leaves ≤ q h ∧ ∀ x, t.run x = f x) :
    Fintype.card (Cube I h) = q h ^ 3 ∧ Nonempty (Packing I h) ∧
    ∀ e : Packing I h,
      2 * count (extended f e) = Fintype.card (Input (Cube I h)) ∧
      (∃ t : DT (Cube I h), t.leaves ≤ q h ^ 3 ∧ ∀ x, t.run x = extended f e x) ∧
      ∀ k : ℕ, ∀ L : (Input (Cube I h) → Bool) → Fin (2^k) → DT (Cube I h),
        (∀ g, 2 * count g = Fintype.card (Input (Cube I h)) →
          (∃ t : DT (Cube I h), t.leaves ≤ q h ^ 3 ∧ ∀ x, t.run x = g x) →
          2 * Fintype.card (Fin (2^k)) ≤ 3 * (univ.filter fun a =>
            q h ^ 3 * errors g (L g a) ≤ Fintype.card (Input (Cube I h))).card) →
        47 * Fintype.card (TrialTape I h m k × TrialTape I h m k) ≤
          64 * (univ.filter fun z : TrialTape I h m k × TrialTape I h m k =>
            m * errors f (selectTree f (fun a => decode (L (extended f e) a)) z)
              ≤ Fintype.card (Input I)).card := by
  refine ⟨size bits, slots bits, fun e => ?_⟩
  have bal := lift_balanced f (fill e) (fun a _ => fair (atAddress e a))
  have fits := lift_small f (fill e) (addresses h) small
    (fun a _ => by rw [fill,move_leaf,leaves])
  refine ⟨bal,fits,fun k L ok => ?_⟩
  exact decode_two f (fill e) (L (extended f e)) (addresses h) hm wide (ok _ bal fits)

end Profile.Private
