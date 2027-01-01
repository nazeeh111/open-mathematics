import Direct.RepeatCutRun
import Mathlib.Data.Finset.Prod

/-!
# Writing an ordinary tree for two lists of forcing rows

Use every positive-negative pair. A stop predicts one if some positive
row remains, breaking ties in favor of that sign. If a covered input is
misclassified, a pair must still be present at its stop.
-/

open Finset UniformBarrier Direct.Repetition.Filter
namespace Direct.Repetition.Cut

variable {I U V : Type} {P : U → Finset I} {N : V → Finset I}
  {A : Finset U} {B : Finset V} {F : Face I} {x : Input I} {i : I} {b : Bool}

def rows (P : U → Finset I) (N : V → Finset I) : Rows I (U × V) :=
  fun p b => if b then P p.1 else N p.2

def Covered (P : U → Finset I) (N : V → Finset I) (A : Finset U) (B : Finset V)
    (x : Input I) (b : Bool) : Prop :=
  if b then ∃ p ∈ A, ∀ j ∈ P p, x j = true else ∃ n ∈ B, ∀ j ∈ N n, x j = false

variable [DecidableEq I]

def outside (P : U → Finset I) (A : Finset U) (i : I) := A.filter fun p => i ∉ P p

theorem keep_low :
    keep (rows P N) (A ×ˢ B) i false = outside P A i ×ˢ B := by
  ext p
  simp [keep,rows,outside,and_assoc,and_left_comm,and_comm]

theorem keep_high :
    keep (rows P N) (A ×ˢ B) i true = A ×ˢ outside N B i := by
  ext p
  simp [keep,rows,outside,and_assoc]

theorem covered_low (cov : Covered P N A B x b) (e : x i = false) :
    Covered P N (outside P A i) B x b := by
  cases b
  · exact cov
  · obtain ⟨p,m,s⟩ := cov
    have out : i ∉ P p := fun h => Bool.false_ne_true (e.symm.trans (s i h))
    exact ⟨p,mem_filter.mpr ⟨m,out⟩,s⟩

theorem covered_high (cov : Covered P N A B x b) (e : x i = true) :
    Covered P N A (outside N B i) x b := by
  cases b
  · obtain ⟨n,m,s⟩ := cov
    have out : i ∉ N n := fun h => Bool.false_ne_true ((s i h).symm.trans e)
    exact ⟨n,mem_filter.mpr ⟨m,out⟩,s⟩
  · exact cov

def output (P : U → Finset I) : Finset U → Batch I → DT I
  | A, .stop => .leaf (decide A.Nonempty)
  | A, .ask i l h => .ask i (output P (outside P A i) l) (output P A h)

theorem output_depth (P : U → Finset I) (A : Finset U) (u : Batch I) :
    depth (output P A u) = u.depth := by
  induction u generalizing A with
  | stop => rfl
  | ask i l h il ih => rw [output,depth,il,ih,Batch.depth]

theorem output_fresh (P : U → Finset I) (A : Finset U) {u : Batch I} (fr : OnFace u F) :
    Fresh (output P A u) F := by
  induction u generalizing A F with
  | stop => exact True.intro
  | ask i l h il ih =>
    obtain ⟨v,a,b⟩ := on_ask.mp fr
    exact ⟨v,il _ a,ih _ b⟩

omit [DecidableEq I] in
theorem leaves_depth (t : DT I) : t.leaves ≤ 2^(depth t) := by
  induction t with
  | leaf => exact le_rfl
  | ask i l h il ih =>
    rw [UniformBarrier.Tree.leaves,depth,pow_succ,Nat.mul_two]
    exact Nat.add_le_add
      (il.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left _ _)))
      (ih.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right _ _)))

theorem error_marked (u : Batch I) (cov : Covered P N A B x b)
    (wrong : (output P A u).run x ≠ b) :
    (run (rows P N) x (A ×ˢ B) u).Nonempty := by
  induction u generalizing A B with
  | stop =>
    cases b
    · obtain ⟨n,m,_⟩ := cov
      have a : A.Nonempty := nonempty_iff_ne_empty.mpr
        (by simpa [output,UniformBarrier.Tree.run] using wrong)
      obtain ⟨p,s⟩ := a
      exact ⟨(p,n),mem_product.mpr ⟨s,m⟩⟩
    · obtain ⟨p,m,_⟩ := cov
      have a : A.Nonempty := ⟨p,m⟩
      simp [output,UniformBarrier.Tree.run,a] at wrong
  | ask i l h il ih =>
    cases e : x i
    · simp only [run,e,Bool.false_eq_true,↓reduceIte,keep_low]
      exact il (covered_low cov e) (by simpa [output,UniformBarrier.Tree.run,e] using wrong)
    · simp only [run,e,↓reduceIte,keep_high]
      exact ih (covered_high cov e) (by simpa [output,UniformBarrier.Tree.run,e] using wrong)

end Direct.Repetition.Cut
