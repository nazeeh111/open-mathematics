import Direct.OverlapProgram
import Direct.OverlapCharge
import Direct.OverlapPrice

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

theorem Model.optimized (h : Model w t P v C f) : Capacity (sharpBudget t w) f := by
  intro x T dis live
  let k := w / 2
  have fee := h.scaled (k+1) (k^k) ((w-k)*(k+1)^k) (Nat.succ_pos k)
    (geometric_rate w k rfl) dis live
  change (∑ B ∈ T, B.card) ≤ t*(w-k)*(k+1)^(k+1)/k^k
  apply (Nat.le_div_iff_mul_le (denominator k)).mpr
  refine fee.trans (le_of_eq ?_)
  rw [pow_succ (k+1) k]
  ring

def ceiling (t w : ℕ) := min (t*w*w) (sharpBudget t w)

theorem Model.cap (h : Model w t P v C f) (pos : 0 < w) : Capacity (ceiling t w) f := by
  intro x T dis live
  exact le_min (h.limit pos x T dis live) (h.optimized x T dis live)

/-- A single choice of the family of programs precedes the target, the
term list, even its index type, and the arbitrary Boolean readout. -/
theorem learn_hidden (I : Type) [Fintype I] [DecidableEq I] (w t : ℕ) (pos : 0 < w) :
    ∃ Q : Tape I (t*w) → Program I (UniformBarrier.Tree I),
      (∀ z, (Q z).cost ≤ expense (Fintype.card I) (t*w) (ceiling t w)) ∧
      (∀ z f, height ((Q z).run f) ≤ ceiling t w ∧ ((Q z).run f).leaves ≤ 2^(ceiling t w)) ∧
      ∀ (f : Fn I) (J : Type) (P : J → Finset I) (v : J → Input I) (C : Finset J),
        Model w t P v C f →
        3 * Fintype.card (Tape I (t*w)) ≤
          4 * (univ.filter fun z => ∀ x, ((Q z).run f).run x = f x).card := by
  have av : ∀ z : Tape I (t*w),
      Reads (expense (Fintype.card I) (t*w) (ceiling t w)) (fun f => build z f (ceiling t w) (ceiling t w)) :=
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
  exact success h.small (h.cap pos)

end Direct.Overlap
