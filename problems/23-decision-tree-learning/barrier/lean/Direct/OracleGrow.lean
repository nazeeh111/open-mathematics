import Direct.OracleSample

/-!
Find a support by querying derivatives, without a formula or a coefficient
list. At each step only the sample, the current oracle and its one-bit
differences are inspected. Any fixed tie-breaking order works.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Oracle

variable {I : Type} [Fintype I] [DecidableEq I] {D : ℕ}

def seen (z : Tape I D) (f : Fn I) : Finset I :=
  univ.filter fun i => noticed z (diff f i)

def grow (z : Tape I D) (f : Fn I) : ℕ → Finset I
  | 0 => ∅
  | k+1 =>
    if h : (seen z f).Nonempty then
      insert h.choose (grow z (diff f h.choose) k)
    else ∅

theorem grow_card (z : Tape I D) (f : Fn I) (k : ℕ) :
    (grow z f k).card ≤ k := by
  induction k generalizing f with
  | zero => simp [grow]
  | succ k ih =>
    rw [grow]
    split
    · exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih _))
    simp

def Moves (f : Fn I) (S : Finset I) (x : Input I) : Prop :=
  ∃ y, (∀ j ∉ S, y j = x j) ∧ f y ≠ f x

omit [Fintype I] in
theorem diff_witness {f : Fn I} {S : Finset I} {i : I} {x : Input I}
    (h : Moves (diff f i) S x ∨ diff f i x = true) : Moves f (insert i S) x := by
  by_contra no
  unfold Moves at no
  push_neg at no
  have pair : ∀ a : Input I, (∀ j ∉ S, a j = x j) → diff f i a = false := by
    intro a agr
    have l : ∀ j ∉ insert i S, a j = x j :=
      fun j hj => agr j (fun h' => hj (mem_insert_of_mem h'))
    have r : ∀ j ∉ insert i S, turn i a j = x j := by
      intro j hj
      have ne : j ≠ i := fun eq => hj (mem_insert.mpr (Or.inl eq))
      simp [turn,ne,l j hj]
    simp [diff,no a l,no _ r]
  have self := pair x (fun _ _ => rfl)
  rcases h with ⟨y,hy,ne⟩|yes
  · exact ne ((pair y hy).trans self.symm)
  · simp [self] at yes

/-- Base case and every recursive branch, with just the finite sample
tests from family. A nonempty result works against every completion. -/
theorem grow_spec {z : Tape I D} (f : Fn I) (k : ℕ) (small : Low k f)
    (test : Honest z (family f k)) :
    ((grow z f k = ∅) ∧ ∀ x y, f x = f y) ∨
    ((grow z f k).Nonempty ∧ ∀ x, Moves f (grow z f k) x) := by
  induction k generalizing f with
  | zero => exact Or.inl ⟨rfl,small⟩
  | succ k ih =>
    rw [grow]
    split
    next h =>
      have hit : noticed z (diff f h.choose) := (mem_filter.mp h.choose_spec).2
      have sub : Honest z (family (diff f h.choose) k) :=
        fun g hg => test g (family_step f k h.choose hg)
      refine Or.inr ⟨insert_nonempty _ _,fun x => diff_witness ?_⟩
      rcases ih _ (small h.choose) sub with ⟨_,flat⟩|⟨_,varies⟩
      · obtain ⟨j,hj⟩ := hit
        exact Or.inr ((flat x (z j)).trans hj)
      · exact Or.inl (varies x)
    next h =>
      refine Or.inl ⟨rfl,edges ?_⟩
      intro i x
      by_contra! ne
      have nz : diff f i x = true := by simpa using ne
      have hit := test _ (family_step f k i (family_self _ _)) ⟨x,nz⟩
      exact h ⟨i,mem_filter.mpr ⟨mem_univ _,hit⟩⟩

end Direct.Oracle
