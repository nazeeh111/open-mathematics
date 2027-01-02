import Direct.SectionDepthBlocks
import Direct.RepeatCutLists

/-!
# Reading whole gates in a logical tree

A logical test can be implemented by reading every listed position, then
proceeding to the appropriate child. Pruning at the end suppresses repeats
even if two lists overlap.
-/

open Finset UniformBarrier
noncomputable section
namespace Direct.Section.Depth
open Repetition.Cut

variable {I X : Type} [DecidableEq X]

private def readAll (next : Input X → DT X) : List X → Input X → DT X
  | [], y => next y
  | p :: ps, y => .ask p
    (readAll next ps (Function.update y p false))
    (readAll next ps (Function.update y p true))

private theorem readAll_run (next : Input X → DT X) (ps : List X) (x y : Input X) :
    (readAll next ps y).run x = (next fun p => if p ∈ ps then x p else y p).run x := by
  induction ps generalizing y with
  | nil => simp [readAll]
  | cons p ps ih =>
    have same : (fun q => if q ∈ ps then x q else Function.update y p (x p) q) =
        fun q => if q ∈ p :: ps then x q else y q := by
      funext q
      by_cases e : q = p
      · subst q
        simp
      · simp [e]
    have h := ih (Function.update y p (x p))
    rw [same] at h
    cases e : x p <;> simpa [readAll, Tree.run, e] using h

private theorem readAll_depth (next : Input X → DT X) (ps : List X) (y : Input X)
    {n : ℕ} (short : ∀ z, depth (next z) ≤ n) :
    depth (readAll next ps y) ≤ n + ps.length := by
  induction ps generalizing y with
  | nil => exact short y
  | cons p ps ih =>
    rw [readAll, depth, List.length_cons, ← Nat.add_assoc]
    exact Nat.succ_le_succ (max_le (ih _) (ih _))

/-- Read the set, then use a continuation correct on that answer. -/
theorem query_then {f : Input X → Bool} (S : Finset X) {n : ℕ}
    (next : ∀ y, ∃ t : DT X, depth t ≤ n ∧ ∀ x, Agrees S x y → t.run x = f x) :
    ∃ t : DT X, depth t ≤ n + S.card ∧ t.run = f := by
  choose t short correct using next
  refine ⟨readAll t S.toList (fun _ => false), ?_, ?_⟩
  · simpa only [length_toList] using readAll_depth t S.toList (fun _ => false) short
  funext x
  rw [readAll_run]
  exact correct _ x (fun i hi => by simp [hi])

/-- Every Boolean rule on a finite cube has a comparison tree. -/
theorem represented [Fintype X] (f : Input X → Bool) : ∃ t : DT X, t.run = f := by
  refine ⟨readAll (fun x => .leaf (f x)) univ.toList (fun _ => false), ?_⟩
  funext x
  simp [readAll_run, Tree.run]

private def expand (B : I → Finset X) (G : I → Input X → Bool) : DT I → DT X
  | .leaf b => .leaf b
  | .ask i l r => readAll (fun y => if G i y then expand B G r else expand B G l)
      (B i).toList (fun _ => false)

private theorem expand_run {B : I → Finset X} {G : I → Input X → Bool}
    (support : Supported B G) (t : DT I) (x : Input X) :
    (expand B G t).run x = t.run fun i => G i x := by
  induction t with
  | leaf => rfl
  | ask i l r il ir =>
    rw [expand, readAll_run, Tree.run]
    have eq : G i (fun p => if p ∈ (B i).toList then x p else false) = G i x :=
      support i _ _ fun p hp => by simp [hp]
    rw [eq]
    split
    · exact ir
    · exact il

/-- Largest sum of the specified query costs along a root-to-leaf path. -/
def pathCost (w : I → ℕ) : DT I → ℕ
  | .leaf _ => 0
  | .ask i l r => w i + max (pathCost w l) (pathCost w r)

theorem pathCost_scale (w : I → ℕ) (c : ℕ) (t : DT I) :
    pathCost (fun i => c * w i) t = c * pathCost w t := by
  induction t with
  | leaf => simp [pathCost]
  | ask i l r il ir =>
    rw [pathCost, pathCost, il, ir, Nat.mul_add]
    rcases le_total (pathCost w l) (pathCost w r) with e|e
    · rw [max_eq_right e, max_eq_right (Nat.mul_le_mul_left c e)]
    · rw [max_eq_left e, max_eq_left (Nat.mul_le_mul_left c e)]

theorem pathCost_constant (c : ℕ) (t : DT I) :
    pathCost (fun _ => c) t = depth t * c := by
  have e : pathCost (fun _ => 1) t = depth t := by
    induction t with
    | leaf => rfl
    | ask i l r il ir => rw [pathCost, depth, il, ir, Nat.add_comm]
  simpa only [Nat.mul_one, Nat.one_mul, e, Nat.mul_comm c] using pathCost_scale (fun _ => 1) c t

private theorem expand_cost {B : I → Finset X} (G : I → Input X → Bool) (t : DT I)
    {w : I → ℕ} (width : ∀ i, (B i).card ≤ w i) :
    depth (expand B G t) ≤ pathCost w t := by
  induction t with
  | leaf => exact le_rfl
  | ask i l r il ir =>
    rw [expand, pathCost, Nat.add_comm]
    apply le_trans (readAll_depth _ _ _ (n := max (pathCost w l) (pathCost w r)) ?_)
    · exact Nat.add_le_add_left (by simpa using width i) _
    intro x
    split
    · exact ir.trans (le_max_right ..)
    · exact il.trans (le_max_left ..)

theorem prune_cost (w : X → ℕ) (t : DT X) (A : Face X) :
    pathCost w (prune t A) ≤ pathCost w t := by
  induction t generalizing A with
  | leaf => exact le_rfl
  | ask p l r il ir =>
    rw [prune, pathCost]
    cases A p with
    | none => exact Nat.add_le_add_left (max_le_max (il _) (ir _)) _
    | some v =>
      cases v
      · exact (il A).trans ((le_max_left ..).trans (Nat.le_add_left ..))
      · exact (ir A).trans ((le_max_right ..).trans (Nat.le_add_left ..))

theorem prune_depth (t : DT X) (A : Face X) : depth (prune t A) ≤ depth t := by
  simpa only [pathCost_constant, Nat.mul_one] using prune_cost (fun _ => 1) t A

/-- Reading the listed positions yields an ordinary tree, including when
later gates share some or all of those positions. -/
theorem read_weighted {B : I → Finset X} {G : I → Input X → Bool}
    (support : Supported B G) {w : I → ℕ} (width : ∀ i, (B i).card ≤ w i) (t : DT I) :
    ∃ u : DT X, Fresh u blank ∧ (∀ x, u.run x = t.run fun i => G i x) ∧
      depth u ≤ pathCost w t := by
  refine ⟨prune (expand B G t) blank, prune_fresh _ _, fun x => ?_,
    (prune_depth _ _).trans (expand_cost _ _ width)⟩
  rw [prune_run _ (show Fits blank x from by simp [Fits, blank]), expand_run support]

theorem read_gates {B : I → Finset X} {G : I → Input X → Bool}
    (support : Supported B G) {b : ℕ} (width : ∀ i, (B i).card ≤ b) (t : DT I) :
    ∃ u : DT X, Fresh u blank ∧ (∀ x, u.run x = t.run fun i => G i x) ∧
      depth u ≤ depth t * b := by
  simpa only [pathCost_constant] using read_weighted support (w := fun _ => b) width t

end Direct.Section.Depth
