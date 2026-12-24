import Direct.CrownSeek

/-! Every disagreement from a short pivotal pair permits enlargement inside all containing modules. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] {S A : Finset I}
  {f : Fb I} {x y u : Input I}

def boundary (f : Fb I) (S A : Finset I) (x : Input I) : Prop :=
  ∀ a, (∀ i ∈ A, a i = x i) → live (slice f S a)

theorem from_pair {v w : Input I} (first : ∀ a, (∀ i ∈ A, a i = x i) →
    slice f S a v = false) (second : ∀ a, (∀ i ∈ A, a i = x i) →
    slice f S a w = true) : boundary f S A x := by
  intro a eq
  exact ⟨v,w,by rw [first a eq, second a eq]; decide⟩

theorem force_enlargement [Fintype I] (cover : boundary f S A x)
    (active : live (slice f S y)) (bad : slice f S y u ≠ slice f S x u) :
    (∃ k ∈ univ \ A, needed f S k) ∨
    (∃ D ∈ A.powerset, marked f S y (splice (univ \ A) y x) u (slice f S x u) D ∧
        D.Nonempty ∧ ∀ k ∈ D, needed f S k) := by
  have all : ∀ D, D ⊆ univ \ A → live (slice f S (splice D y x)) := by
    intro D sub
    apply cover
    intro i hi
    have out : i ∉ D := fun h => (mem_sdiff.mp (sub h)).2 hi
    simp [splice,out]
  by_cases h : slice f S (splice (univ \ A) y x) u = slice f S x u
  · right
    apply seek_mask (all _ (Subset.refl _)) h
    have eq : splice A y (splice (univ \ A) y x) = y := by
      ext i
      by_cases p : i ∈ A <;> simp [p,splice]
    unfold marked
    rw [eq]
    exact ⟨active,bad⟩
  exact Or.inl (seek_walk all (Ne.symm h))

theorem stay_inside {k : I} {M : Finset I} (ok : moduleOn f M)
    (sub : S ⊆ M) (step : needed f S k) : insert k S ⊆ M ∧ S.card < (insert k S).card := by
  exact ⟨insert_subset (step.2 M sub ok) sub, by rw [card_insert_of_not_mem step.1]; omega⟩

end Direct.Crown
