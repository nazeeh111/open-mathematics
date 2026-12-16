import PositiveWindows

/-! The additional finite order for the promise theorem. Edges here are
those of the two panels AXa and AYa, with the first Y pass in the
registration at both ends. They are exactly the comparison window. -/
namespace ThreeRows

def reverseWindow : List Nat :=
  [48,0,16,64,80,32,33,81,65,17,20,19,18,66,69,23,
   24,72,71,70,86,54,55,56,8,7,53,50,2,3,4,5,
   51,52,6,9,57,87,73,25,26,74,90,42,41,89,88,40,
   45,93,77,29,13,61,60,12,28,76,92,44,43,91,75,27,
   11,59,62,14,30,78,94,46,47,95,79,31,15,63,58,10,
   22,68,67,21,1,49,37,83,84,38,39,85,82,34,35,36]

def exceptions : List Nat := [1,9,49,57]

def hit (e g : Arrow) : Prop :=
  e.page = 1 ∧ min e.a e.b = 39 ∧ min g.a g.b ∈ exceptions

def exactly (r : Rank) (e g : Arrow) :=
  (Separated r e g ∧ Separated r g e) ↔ ¬ (hit e g ∨ hit g e)

instance (r e g) : Decidable (exactly r e g) := by
  unfold exactly Separated hit
  infer_instance

set_option maxHeartbeats 90000000
set_option maxRecDepth 60000

theorem one_hinge_window :
    reverseWindow.length = 96 ∧
    (∀ i : Fin 96, i.val ∈ reverseWindow) ∧
    reverseWindow.take 6 = [48,0,16,64,80,32] ∧
    (reverseWindow.drop 72).take 6 = [47,95,79,31,15,63] ∧
    (∀ e ∈ comparisonTest.edges, place reverseWindow e.a < place reverseWindow e.b) ∧
    (∀ e ∈ comparisonTest.edges, ∀ g ∈ comparisonTest.edges, e.page = g.page →
      exactly (place reverseWindow) e g) := by decide +kernel

end ThreeRows
