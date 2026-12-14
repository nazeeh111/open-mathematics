import CornerProofs
import PositiveWindows

/-! The four head lists and the repairs of the two corners. Enumeration
is confined to these bounded lists. Cells are numbered block by block. -/
namespace ThreeRows.Corners
open Stamps

def good : List Nat :=
  [4,17,28,41,52,57,44,33,20,9,14,23,38,47,62,34,45,58,59,60,61,
   46,35,36,37,22,10,11,12,13,8,7,6,1,0,5,2,19,32,31,30,43,56,55,
   54,49,50,51,40,25,24,39,48,53,42,29,18,15,26,27,16,3,21]
def near : List Nat :=
  [4,17,26,29,20,9,14,23,32,21,31,22,10,11,12,13,8,7,6,1,0,5,2,
   19,28,27,24,25,16,15,18,3,30]
def lower : List Nat :=
  [4,17,26,29,20,9,14,10,11,12,13,8,7,6,1,0,2,3,5,23,21,22,19,
   16,15,18,32,31,28,27,24,25,30]
def flip : List Nat :=
  [4,17,26,29,20,9,14,23,32,30,31,22,10,11,12,13,8,7,6,1,0,5,2,
   19,28,25,24,27,18,15,16,3,21]

def layout : List Head → Nat → List PanelAt
  | [],_ => []
  | h::t,b =>
    let p : PanelAt := ⟨h,b,[]⟩
    p :: layout t p.limit

def five := layout [D,I,D,J,D] 0
def three := layout [D,J,I] 0
def other := layout [D,I,J] 0

def terminals (ps : List PanelAt) :=
  [0,1,2].flatMap fun r =>
    (if r == 1 then ps.reverse else ps).map fun p => p.cell r (p.width-1)

def arrows (ps : List PanelAt) := ps.flatMap PanelAt.edges

def across : List Arrow :=
  (five[2]'(by decide)).joins (five[4]'(by decide))

def ready (n : Nat) (ps : List PanelAt) (w : List Nat) (es : List Arrow) : Prop :=
  w.length = n ∧ (∀ i : Fin n, i.val ∈ w) ∧
  w.filter (fun i => (terminals ps).contains i) = terminals ps ∧
  Exposed w es 0 (terminals ps)

instance (n ps w es) : Decidable (ready n ps w es) := by unfold ready; infer_instance

def valid (n : Nat) (ps : List PanelAt) (w : List Nat) (es : List Arrow) : Prop :=
  ready n ps w es ∧ Fits es (place w)

instance (n ps w es) : Decidable (valid n ps w es) := by unfold valid; infer_instance

/-- The two ordered pairs with alternating endpoints in the near order. -/
def alternating : List (Arrow × Arrow) :=
  [(⟨21,22,0⟩,⟨31,30,0⟩), (⟨21,18,3⟩,⟨27,30,3⟩)]

def findPairs (w : List Nat) (es : List Arrow) :=
  es.flatMap fun e => es.filterMap fun f =>
    if e.page = f.page ∧ place w e.a < place w f.a ∧
       place w f.a < place w e.b ∧ place w e.b < place w f.b
    then some (e,f) else none

def top (i : Nat) : Bool :=
  three.any fun p => decide (p.base ≤ i ∧ i < p.base + p.width)

def below : List Arrow :=
  (arrows three).filter fun e => !top e.a && !top e.b

def repair (l r : Bool) : List Nat :=
  if l && r then near.map fun x => if x == 21 then 30 else if x == 30 then 21 else x
  else if l then (near.erase 21).dropLast ++ [21,30]
  else if r then near.flatMap fun x => if x == 21 then [21,30] else if x == 30 then [] else [x]
  else near

def changes (l r : Bool) :=
  (arrows three).map fun e =>
    let atCorner := fun c => e.a == c || e.b == c
    if (l && atCorner 21) || (r && atCorner 30) then ⟨e.b,e.a,e.page⟩ else e

set_option maxHeartbeats 90000000
set_option maxRecDepth 100000

theorem good_order : valid 63 five good (arrows five ++ across) := by decide +kernel

theorem near_order :
    ready 33 three near (arrows three) ∧
    (∀ e ∈ arrows three, place near e.a < place near e.b) ∧
    findPairs near (arrows three) = alternating := by decide +kernel

theorem lower_order : valid 33 three lower below := by decide +kernel

theorem flip_order : valid 33 other flip (arrows other) := by decide +kernel

theorem repair_orders : ∀ l r : Bool, (l || r) = true →
    valid 33 three (repair l r) (changes l r) := by decide +kernel

end ThreeRows.Corners
