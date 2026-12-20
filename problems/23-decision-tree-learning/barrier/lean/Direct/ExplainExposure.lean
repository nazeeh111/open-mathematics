import Direct.ExplainFill

/-! Charging prescribed answers on adaptively chosen subsets of the input. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1400000

namespace Short
open UniformBarrier

variable {I : Type} [DecidableEq I]

/-- Two paths that agree on all commonly tested bits use the same set. -/
theorem same_path (t : UniformBarrier.Tree I) (X Y : Input I)
    (known : ∀ i ∈ t.tested X, i ∈ t.tested Y → X i = Y i) :
    t.tested X = t.tested Y := by
  induction t with
  | leaf => rfl
  | ask i l r hl hr =>
    have e := known i (mem_insert_self _ _) (mem_insert_self _ _)
    simp only [UniformBarrier.Tree.tested,e] at known ⊢
    cases h : Y i with
    | false =>
      simp only [h,Bool.false_eq_true,if_false] at known ⊢
      exact congrArg (insert i) (hl fun j a b =>
        known j (mem_insert_of_mem a) (mem_insert_of_mem b))
    | true =>
      simp only [h,if_true] at known ⊢
      exact congrArg (insert i) (hr fun j a b =>
        known j (mem_insert_of_mem a) (mem_insert_of_mem b))

variable [Fintype I]

/-- If an adaptive tree exposes at least k distinct bits in U on an
event, each with its specified value, the event has mass at most 2^(-k).
Which k bits get exposed need not be known in advance. -/
theorem exposure (t : UniformBarrier.Tree I) (U : Finset I) (C : Finset (Input I)) (k : ℕ)
    (amount : ∀ X ∈ C, k ≤ (t.tested X ∩ U).card)
    (agree : ∀ X ∈ C, ∀ Y ∈ C, ∀ i ∈ U, i ∈ t.tested X → i ∈ t.tested Y → X i = Y i) :
    C.card * 2^k ≤ Fintype.card (Input I) := by
  let S := fun X : C => t.tested X.val ∩ U
  have emb (X : C) : Nonempty ((Fin k → Bool) ↪ (↥(S X) → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) (amount _ X.property)
  let g := fun X => Classical.choice (emb X)
  let f := fun p : C × (Fin k → Bool) => overwrite (S p.1) p.1.val (g p.1 p.2)
  suffices Function.Injective f by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective f this
  rintro ⟨X,x⟩ ⟨Y,y⟩ h
  have outside (i) (a : i ∉ S X) (b : i ∉ S Y) : X.val i = Y.val i := by
    simpa [f,overwrite,a,b] using congrFun h i
  have eq : t.tested X.val = t.tested Y.val := by
    apply same_path
    intro i a b
    by_cases hi : i ∈ U
    · exact agree _ X.property _ Y.property i hi a b
    exact outside i (by simp [S,hi]) (by simp [S,hi])
  have same : X = Y := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S X
    · obtain ⟨a,b⟩ := mem_inter.mp hi
      exact agree _ X.property _ Y.property i b a (eq ▸ a)
    exact outside i hi (by simpa [S,eq] using hi)
  subst Y
  have last : x = y := by
    apply (g X).injective
    funext i
    simpa [f,overwrite] using congrFun h i.val
  rw [last]

end Short

end Direct.Explain
