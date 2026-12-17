import Direct.OverlapProgram
import Direct.OverlapCharge

/-! The learner receives only membership answers. Both time-consuming
operations, finding the blocks and building both children, are charged
for their membership queries on every tape. -/

open Finset UniformBarrier Direct.Oracle Direct.Primes
open scoped Classical
noncomputable section
namespace Direct.Overlap

set_option maxHeartbeats 1600000

variable {I J : Type} [Fintype I] [DecidableEq I]
  {P : J → Finset I} {v : J → Input I} {C : Finset J} {w t : ℕ} {f : Fn I}

theorem Model.limit (h : Model w t P v C f) (pos : 0 < w) : Capacity (t*w*w) f :=
  fun _ _ dis hit => h.blocks pos dis hit

/-- A single choice of the family of programs precedes the target, the
term list, even its index type, and the arbitrary Boolean readout. -/
theorem learn_hidden (I : Type) [Fintype I] [DecidableEq I] (w t : ℕ) (pos : 0 < w) :
    ∃ Q : Tape I (t*w) → Program I (UniformBarrier.Tree I),
      (∀ z, (Q z).cost ≤ expense (Fintype.card I) (t*w) (t*w*w)) ∧
      (∀ z f, height ((Q z).run f) ≤ t*w*w ∧ ((Q z).run f).leaves ≤ 2^(t*w*w)) ∧
      ∀ (f : Fn I) (J : Type) (P : J → Finset I) (v : J → Input I) (C : Finset J),
        Model w t P v C f →
        3 * Fintype.card (Tape I (t*w)) ≤
          4 * (univ.filter fun z => ∀ x, ((Q z).run f).run x = f x).card := by
  have av : ∀ z : Tape I (t*w),
      Reads (expense (Fintype.card I) (t*w) (t*w*w)) (fun f => build z f (t*w*w) (t*w*w)) :=
    fun z => reads_build z _ _
  unfold Reads at av
  choose Q cost eq using av
  refine ⟨Q,cost,?_,?_⟩
  · intro z f
    rw [eq]
    exact ⟨max_depth _ _ _ _,
      (number _).trans (Nat.pow_le_pow_right (by decide) (max_depth _ _ _ _))⟩
  intro f J P v C h
  simp only [eq]
  exact success h.small (h.limit pos)

end Direct.Overlap
