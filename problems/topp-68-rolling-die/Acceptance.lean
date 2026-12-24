import RollingDieCycle.Results

/-!
Downstream statement check for the public proof in riderdecade's repository,
revision b7da17d48b0ad2518e8e4d4979394a84dd47e213. That proof imports
Luka Uljaj's board compiler and complexity framework. See README.md for scope.
-/

namespace Topp68
open DiceSwitch DiceReduction

/-- Translate one square and roll the full (top, east, south) triple. -/
def move (a b : Visit) : Prop :=
  let y := a.square.1
  let x := a.square.2
  let v := b.square.1
  let u := b.square.2
  let p := pose a.orientation
  let q := pose b.orientation
  ((y = v+1 ∧ x = u) ∧ (⟨p.southFace, p.eastFace, 7-p.top⟩ : Pose) = q) ∨
  ((y = v ∧ x+1 = u) ∧ (⟨7-p.eastFace, p.top, p.southFace⟩ : Pose) = q) ∨
  ((y+1 = v ∧ x = u) ∧ (⟨7-p.southFace, p.eastFace, p.top⟩ : Pose) = q) ∨
  ((y = v ∧ x = u+1) ∧ (⟨p.eastFace, 7-p.top, p.southFace⟩ : Pose) = q)

theorem moves_agree : move = LegalMove := by
  funext a b
  rcases a with ⟨⟨y,x⟩,p⟩
  rcases b with ⟨⟨v,u⟩,q⟩
  rfl

/-- No distinguished starting square. The last roll must reach the very
first visit, including its orientation. -/
def fullTour (b : Board) (vs : List Visit) : Prop :=
  (vs.map Visit.square).Perm
    ((List.range b.height).flatMap fun y => (List.range b.width).map fun x => (y,x)) ∧
  (∀ v ∈ vs, (pose v.orientation).top = b.label v.square) ∧
  Consecutive move vs ∧ 3 ≤ vs.length ∧
  ∃ a z, vs.head? = some a ∧ vs.getLast? = some z ∧ move z a

theorem tour_iff (b : Board) (vs : List Visit) :
    fullTour b vs ↔ CycleRoute b vs := by
  unfold fullTour
  rw [moves_agree]
  exact (RollingDieCycle.Results.cycleRoute_iff b vs).symm

def problem (x : List Bool) : Prop :=
  ∃ b, Encoding.readBoard x = some b ∧ ∃ vs, fullTour b vs

theorem problem_eq : problem = Encoding.cycleLanguage := by
  funext x
  apply propext
  rw [RollingDieCycle.Results.cycleLanguage_iff]
  simp only [problem, tour_iff]

/-- Membership and reduction from every language with a bounded recognizer. -/
theorem classification :
    Nonempty (Cook.NPRecognizer problem) ∧
    ∀ L : Cook.Complexity.Language, Cook.NPRecognizer L →
      Nonempty (Cook.Complexity.ManyOne L problem) := by
  rw [problem_eq]
  exact RollingDieCycle.Results.board_cycle_npComplete

/-- The bridge is confined to successful outputs of the strip compiler. -/
theorem replacement {events : List Strip.Event} {b : Board}
    (ok : Printer.compileBoard events = some b) :
    (∃ vs, fullTour (replaceTop b) vs) ↔ ∃ vs, Route b vs := by
  simp only [tour_iff]
  exact RollingDieCycle.Results.compiled_cycle_iff_source ok

/-- The only non-background part of the first ten rows is the
ten-by-six template. Count how many printed labels actually change. -/
def changed : List (Fin 10 × Fin 6) :=
  ((List.finRange 10).flatMap fun y => (List.finRange 6).map fun x => (y,x)).filter
    fun (y,x) => (Printer.frameDigit y x).val != (Printer.bg y.val x.val).val

theorem changed_count : changed.length = 18 := by decide

/-- Check existence of both example boards, their dimensions and their
opposite answers. These are the one- and two-loop inputs of Uljaj's TryIt. -/
theorem examples :
    (∃ b, Printer.compileBoard [.birth 0, .death 0] = some b ∧
      b.width = 6 ∧ b.height = 45 ∧ ∃ vs, fullTour (replaceTop b) vs) ∧
    (∃ b, Printer.compileBoard [.birth 0, .death 0, .birth 0, .death 0] = some b ∧
      b.width = 6 ∧ b.height = 61 ∧ ¬ ∃ vs, fullTour (replaceTop b) vs) := by
  constructor
  · let b := Printer.render 6 (by decide) [.rigid 1, .rigid 3]
    have ok : Printer.compileBoard [.birth 0, .death 0] = some b := by rfl
    exact ⟨b, ok, rfl, rfl, (replacement ok).mpr ((compiled_board_iff ok).mpr ⟨[], rfl⟩)⟩
  · let b := Printer.render 6 (by decide) [.rigid 0, .rigid 1, .rigid 3]
    have ok : Printer.compileBoard [.birth 0, .death 0, .birth 0, .death 0] =
        some b := by rfl
    refine ⟨b, ok, rfl, rfl, ?_⟩
    intro tour
    obtain ⟨_, h⟩ := (compiled_board_iff ok).mp ((replacement ok).mp tour)
    change (4 : Nat) = 2 at h
    contradiction

#print axioms Topp68.classification
#print axioms Topp68.replacement
#print axioms Topp68.changed_count
#print axioms Topp68.examples
end Topp68
