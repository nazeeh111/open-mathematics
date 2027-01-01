import Direct.RepeatCut

/-! Pruning by a face, including all the bits fixed on the way down.
The batch is the first d levels of this pruned tree. Its terminal labels
do not affect row survival. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Cut

variable {I : Type} {P N : Finset I} {F : Face I} {i : I} {l h t : DT I}

def depth : DT I → ℕ
  | .leaf _ => 0
  | .ask _ l h => max (depth l) (depth h) + 1

def top : ℕ → DT I → DT I
  | 0, _ => .leaf false
  | _ + 1, .leaf b => .leaf b
  | d + 1, .ask i l h => .ask i (top d l) (top d h)

theorem top_depth (d : ℕ) (t : DT I) : depth (top d t) ≤ d := by
  induction d generalizing t with
  | zero => exact le_rfl
  | succ d ih =>
    cases t with
    | leaf => exact Nat.zero_le _
    | ask i l h => exact Nat.succ_le_succ (max_le (ih l) (ih h))

variable [DecidableEq I]

def Fresh : DT I → Face I → Prop
  | .leaf _, _ => True
  | .ask i l h, F => F i = none ∧ Fresh l (pin F i false) ∧ Fresh h (pin F i true)

def prune : DT I → Face I → DT I
  | .leaf b, _ => .leaf b
  | .ask i l h, F =>
    match F i with
    | none => .ask i (prune l (pin F i false)) (prune h (pin F i true))
    | some false => prune l F
    | some true => prune h F

def batch (t : DT I) (F : Face I) (d : ℕ) := top d (prune t F)

theorem prune_fresh (t : DT I) (F : Face I) : Fresh (prune t F) F := by
  induction t generalizing F with
  | leaf => exact True.intro
  | ask i l h il ih =>
    rw [prune]
    cases e : F i with
    | none => exact ⟨e,il _,ih _⟩
    | some b =>
      cases b
      · exact il _
      · exact ih _

theorem top_fresh (d : ℕ) (fr : Fresh t F) : Fresh (top d t) F := by
  induction d generalizing t F with
  | zero => exact True.intro
  | succ d ih =>
    cases t with
    | leaf => exact True.intro
    | ask i l h =>
      rw [Fresh] at fr
      exact ⟨fr.1,ih fr.2.1,ih fr.2.2⟩

theorem batch_valid (t : DT I) (F : Face I) (d : ℕ) :
    Fresh (batch t F d) F ∧ depth (batch t F d) ≤ d :=
  ⟨top_fresh d (prune_fresh t F),top_depth d _⟩

theorem prune_run (t : DT I) {x : Input I} (fit : Fits F x) :
    (prune t F).run x = t.run x := by
  induction t generalizing F with
  | leaf => rfl
  | ask i l h il ih =>
    cases e : F i with
    | some b =>
      have v := fit i b e
      cases b
      · simpa [prune,e,UniformBarrier.Tree.run,v] using il fit
      · simpa [prune,e,UniformBarrier.Tree.run,v] using ih fit
    | none =>
      cases v : x i
      · simpa [prune,e,UniformBarrier.Tree.run,v] using
          il ((fits_pin e).mpr ⟨fit,v⟩)
      · simpa [prune,e,UniformBarrier.Tree.run,v] using
          ih ((fits_pin e).mpr ⟨fit,v⟩)

theorem prune_separates (ok : Separates t F P N) : Separates (prune t F) F P N := by
  intro x fit
  rw [prune_run t fit]
  exact ok x fit

theorem separate_children (ok : Separates (.ask i l h) F P N) (free : F i = none) :
    Separates l (pin F i false) P N ∧ Separates h (pin F i true) P N := by
  constructor
  · intro x fit
    obtain ⟨a,v⟩ := (fits_pin free).mp fit
    simpa [UniformBarrier.Tree.run,v] using ok x a
  · intro x fit
    obtain ⟨a,v⟩ := (fits_pin free).mp fit
    simpa [UniformBarrier.Tree.run,v] using ok x a

end Direct.Repetition.Cut
