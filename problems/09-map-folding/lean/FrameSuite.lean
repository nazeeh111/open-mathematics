import FrameReadout

/-! The finitely many placements of raw support windows in whole slots. -/
namespace ThreeRows.Frames
open Lift Transmission

def upright (odd : Bool) : Block := if odd then .g else .G

def solo (odd : Bool) : Frame :=
  {arms := [[upright odd]],reflect := odd,odd := odd}

def three (odd : Bool) : Frame :=
  {arms := [[upright odd],[upright odd],[upright odd]],reflect := odd,odd := odd}

def tip (right : Bool) : Frame :=
  {arms := [[.G,.g],[.G,.g]],join := some right}

/-- The extra piece contributes just its terminal column. -/
inductive Extra where
  | guard | x | y | z
  deriving DecidableEq

def extra (odd : Bool) : Extra → Block
  | .guard => upright odd
  | .x => .X
  | .y => .Y
  | .z => .Z

def forward (flip : Bool) (u v : Extra) : Frame :=
  let arm := fun d => if flip then [.g,.G,extra true d] else [.G,.g,.G]
  {arms := [arm u,arm v], cropLast := true,reflect := flip,odd := flip}

def reverse (flip : Bool) (u v : Extra) : Frame :=
  let arm := fun d => if flip then [extra false d,.g,.G] else [.g,.G,.g]
  {arms := [arm u,arm v], cropFirst := true,reflect := flip,odd := !flip}

def across (east : Bool) (u v : Letter) : Frame :=
  let arm := fun d : Letter =>
    if east then [.G,d.block,.g,.G] else [.g,.G,d.block,.g]
  {arms := [arm u,arm v],cropFirst := !east,cropLast := east,odd := !east}

def compareFrame : Frame :=
  {arms := [[.G,.X,.g],[.G,.Y,.g]],cropFirst := true,cropLast := true}

def singleOK (d : Bool) := (solo d).shows uniqueTest [] [(solo d).single 0 0]

def threeOK (d : Bool) (i j : Nat) :=
  let b := three d
  let source := fun x z => if z = (0 : Nat) then b.weave 0 x 1 else b.weave 0 1 x
  b.shows (jointTest i j) [source 0 i,source 2 j] [b.weave 0 0 2,b.weave 0 2 0]

def tipOK (d : Bool) :=
  let b := tip d
  b.shows (endTest d) (b.singles 0 1) [if d then b.weave 1 1 0 else b.weave 0 0 1]

def moveOK (b : Frame) (q : Test) (s t : Nat) (east : Bool) :=
  let lo := b.weave s 0 1
  let hi := b.weave t 1 0
  b.shows q (b.singles s t ++ [if east then lo else hi]) [if east then hi else lo]

def directOK (d : Bool) (u v : Extra) :=
  moveOK (forward d u v) nextTest 0 1 true ∧ moveOK (reverse d u v) prevTest 1 2 false

def probeOK (u v : Letter) :=
  moveOK (across true u v) (eastTest u.block v.block) 0 2 true ∧
  moveOK (across false u v) (westTest u.block v.block) 1 3 false

def compareOK :=
  compareFrame.shows comparisonTest
    [(compareFrame.weave 0 1 0).drop 36, (compareFrame.weave 2 0 1).take 6] []

instance (d) : Decidable (singleOK d) := by unfold singleOK; infer_instance
instance (d i j) : Decidable (threeOK d i j) := by unfold threeOK; dsimp only; infer_instance
instance (d) : Decidable (tipOK d) := by unfold tipOK; dsimp only; infer_instance
instance (b q s t e) : Decidable (moveOK b q s t e) := by unfold moveOK; dsimp only; infer_instance
instance (d u v) : Decidable (directOK d u v) := by unfold directOK; infer_instance
instance (u v) : Decidable (probeOK u v) := by unfold probeOK; infer_instance
instance : Decidable compareOK := by unfold compareOK; infer_instance

structure Verified : Prop where
  solo : ∀ d, singleOK d
  common00 : ∀ d, threeOK d 0 0
  common01 : ∀ d, threeOK d 0 1
  common11 : ∀ d, threeOK d 1 1
  tip : ∀ d, tipOK d
  direct : ∀ d u v, directOK d u v
  probe : ∀ u v, probeOK u v
  test : compareOK

end ThreeRows.Frames
