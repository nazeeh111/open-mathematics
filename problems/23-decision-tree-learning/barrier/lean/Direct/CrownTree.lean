import Direct.CrownCherries

/-! The syntax of exact trees captures exactly the comparator used for the minimum. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type}

def cherries : UniformBarrier.Tree I → ℕ
  | .leaf _ => 0
  | .ask _ l r => max 1 (cherries l + cherries r)

theorem bound_leaves (t : UniformBarrier.Tree I) : 2 * cherries t ≤ t.leaves ∧ 1 ≤ t.leaves := by
  induction t with
  | leaf => simp [cherries,UniformBarrier.Tree.leaves]
  | ask i l r a b =>
    rw [cherries,UniformBarrier.Tree.leaves]
    omega

variable [DecidableEq I] {f : Fb I} {k : ℕ}

theorem realizes_Ch (a : Ch f k) : ∃ t : UniformBarrier.Tree I, t.run = f ∧ cherries t = k := by
  induction a with
  | leaf b => exact ⟨.leaf b,rfl,rfl⟩
  | @ask f i l r _ _ hl hr =>
    obtain ⟨u,hu,cu⟩ := hl
    obtain ⟨v,hv,cv⟩ := hr
    refine ⟨.ask i u v,?_,by simp [cherries,cu,cv]⟩
    funext x
    simp only [UniformBarrier.Tree.run,hu,hv]
    cases p : x i
    · simpa only [p,Bool.false_eq_true,if_false] using
        (show atBit f i false x = f x by rw [← p]; simp [atBit,pin_self])
    simpa only [p,if_true] using
        (show atBit f i true x = f x by rw [← p]; simp [atBit,pin_self])

variable [Fintype I]

theorem V_compare (t : UniformBarrier.Tree I) : V t.run ≤ cherries t := by
  induction t with
  | leaf c => exact le_of_eq (V_flat _)
  | ask i l r hl hr =>
    have p : atBit (UniformBarrier.Tree.ask i l r).run i false = atBit l.run i false := by
      ext x
      simp [atBit,UniformBarrier.Tree.run,pin]
    have q : atBit (UniformBarrier.Tree.ask i l r).run i true = atBit r.run i true := by
      ext x
      simp [atBit,UniformBarrier.Tree.run,pin]
    have h := V_step (UniformBarrier.Tree.ask i l r).run i
    rw [p,q] at h
    have a := V_pin l.run i false
    have b := V_pin r.run i true
    rw [cherries]
    omega

theorem comparator (t : UniformBarrier.Tree I) (exactly : t.run = f) : 2 * V f ≤ t.leaves := by
  subst f
  have := V_compare t
  have := (bound_leaves t).1
  omega

end Direct.Crown
