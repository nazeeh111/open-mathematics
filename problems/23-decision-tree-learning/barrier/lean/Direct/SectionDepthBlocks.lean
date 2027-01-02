import Direct.RepeatCutBatch

/-!
# Fixing the shared coordinates of a comparison tree

Each input position used by just one gate goes to a separate copy of the
input for that gate. Every other position receives the same baseline in
all gates. The comparison tree may visit positions repeatedly.
-/

open UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Section.Depth
open Repetition.Cut

variable {I X : Type}

/-- Each gate is determined by its listed positions. -/
def Supported (B : I → Finset X) (G : I → Input X → Bool) : Prop :=
  ∀ i x y, (∀ p ∈ B i, x p = y p) → G i x = G i y

def exclusive (B : I → Finset X) (i : I) (p : X) : Prop :=
  p ∈ B i ∧ ∀ j, p ∈ B j → j = i

/-- A gate after the common fixing, padded to the original input type. -/
def residual (B : I → Finset X) (G : I → Input X → Bool) (base : Input X)
    (i : I) (x : Input X) : Bool :=
  G i fun p => if exclusive B i p then x p else base p

private def owner (B : I → Finset X) (p : X) : Option I :=
  if h : ∃ i, exclusive B i p then some h.choose else none

private theorem owner_on {B : I → Finset X} {i : I} {p : X} (hp : p ∈ B i) :
    owner B p = if exclusive B i p then some i else none := by
  unfold owner
  split
  · rename_i h
    have e : i = h.choose := h.choose_spec.2 i hp
    rw [if_pos (show exclusive B i p by rw [e]; exact h.choose_spec), e]
  · rename_i h
    rw [if_neg (fun e => h ⟨i,e⟩)]

private def fillBlocks (B : I → Finset X) (base : Input X) (z : Input (I × X)) :
    Input X := fun p =>
  match owner B p with
  | none => base p
  | some i => z (i,p)

private def fixedTree (B : I → Finset X) (base : Input X) : DT X → DT (I × X)
  | .leaf b => .leaf b
  | .ask p l r =>
    match owner B p with
    | none => if base p then fixedTree B base r else fixedTree B base l
    | some i => .ask (i,p) (fixedTree B base l) (fixedTree B base r)

private theorem fixed_run (B : I → Finset X) (base : Input X) (raw : DT X)
    (z : Input (I × X)) :
    (fixedTree B base raw).run z = raw.run (fillBlocks B base z) := by
  induction raw with
  | leaf => rfl
  | ask p l r il ir =>
    cases e : owner B p with
    | some i => simp [fixedTree, Tree.run, fillBlocks, e, il, ir]
    | none => cases h : base p <;> simp [fixedTree, Tree.run, fillBlocks, e, h, il, ir]

private theorem fixed_leaves (B : I → Finset X) (base : Input X) (raw : DT X) :
    (fixedTree B base raw).leaves ≤ raw.leaves := by
  induction raw with
  | leaf => exact le_rfl
  | ask p l r il ir =>
    rw [fixedTree, Tree.leaves]
    cases owner B p with
    | some i => exact Nat.add_le_add il ir
    | none =>
      cases h : base p
      · exact il.trans (Nat.le_add_right ..)
      · exact ir.trans (Nat.le_add_left ..)

/-- The comparison restricted to the baseline computes the same logical
rule on disjoint blocks. No extra leaves are needed, even for overlaps. -/
theorem fix_shared {B : I → Finset X} {G : I → Input X → Bool} {F : Input I → Bool}
    (support : Supported B G) (base : Input X) (raw : DT X)
    (computes : ∀ x, raw.run x = F fun i => G i x) :
    ∃ t : DT (I × X), t.leaves ≤ raw.leaves ∧
      ∀ z, t.run z = F fun i => residual B G base i fun p => z (i,p) := by
  refine ⟨fixedTree B base raw, fixed_leaves _ _ _, fun z => ?_⟩
  rw [fixed_run, computes]
  apply congrArg F
  funext i
  apply support i
  intro p hp
  unfold fillBlocks
  rw [owner_on hp]
  by_cases e : exclusive B i p <;> simp [e]

end Direct.Section.Depth
