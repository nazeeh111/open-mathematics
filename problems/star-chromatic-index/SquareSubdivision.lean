import Std.Tactic

namespace SquareSubdivision

abbrev Vertex := Nat
abbrev Color := Fin 6


/-- Classify each edge of a window by the sides of its two endpoints. -/
inductive Region where
  | rim | spoke | exterior
  deriving DecidableEq

def region : Bool → Bool → Region
  | true, true => .rim
  | false, false => .exterior
  | _, _ => .spoke

def regionWord (u v w x y : Bool) : List Region :=
  [region u v, region v w, region w x, region x y]

/-- A window meeting the rim and the exterior has one of four shapes up to reversal. -/
theorem mixedWindowShapes : ∀ u v w x y : Bool,
    let word := regionWord u v w x y
    Region.rim ∈ word → Region.exterior ∈ word →
      word ∈ [
        [.exterior, .exterior, .spoke, .rim],
        [.exterior, .spoke, .rim, .rim],
        [.exterior, .spoke, .rim, .spoke],
        [.rim, .spoke, .exterior, .spoke]] ∨
      word.reverse ∈ [
        [.exterior, .exterior, .spoke, .rim],
        [.exterior, .spoke, .rim, .rim],
        [.exterior, .spoke, .rim, .spoke],
        [.rim, .spoke, .exterior, .spoke]] := by decide

structure Edge where
  u : Vertex
  v : Vertex
  color : Color
  deriving DecidableEq

def other (e : Edge) (x : Vertex) : Option Vertex :=
  if x == e.u then some e.v else if x == e.v then some e.u else none

def incident (e f : Edge) : Bool :=
  (other e f.u).isSome || (other e f.v).isSome

def proper : List Edge → Bool
  | [] => true
  | e :: es => es.all (fun f => !incident e f || e.color != f.color) && proper es

def steps (es : List Edge) (x : Vertex) : List (Vertex × Color) :=
  es.filterMap (fun e => (other e x).map (fun y => (y, e.color)))

/-- At the last step a four-edge path may close to its starting vertex. -/
def windowsAt (es : List Edge) (u : Vertex) : Bool :=
  (steps es u).all fun (v,a) =>
    (steps es v).all fun (w,b) =>
      if w == u || w == v then true else
      (steps es w).all fun (x,c) =>
        if x == u || x == v || x == w || a != c then true else
        (steps es x).all fun (y,d) => y == v || y == w || y == x || b != d

def star (es : List Edge) : Bool :=
  proper es && es.all (fun e => windowsAt es e.u && windowsAt es e.v)

def exterior : List Edge :=
  [⟨3,6,2⟩, ⟨6,7,0⟩, ⟨6,8,1⟩, ⟨8,9,2⟩, ⟨3,10,3⟩, ⟨10,11,0⟩,
   ⟨10,12,4⟩, ⟨12,13,3⟩, ⟨4,14,4⟩, ⟨14,15,0⟩, ⟨14,16,1⟩, ⟨16,17,4⟩,
   ⟨4,18,5⟩, ⟨18,19,2⟩, ⟨19,20,5⟩, ⟨18,21,3⟩, ⟨21,22,5⟩, ⟨5,23,2⟩,
   ⟨23,24,1⟩, ⟨23,25,4⟩, ⟨25,26,2⟩, ⟨5,27,3⟩, ⟨27,28,1⟩, ⟨27,29,5⟩, ⟨29,30,3⟩]

def spokes (a b c : Color) : List Edge := [⟨0,3,a⟩, ⟨1,4,b⟩, ⟨2,5,c⟩]

def contracted : List Edge :=
  [⟨0,1,1⟩, ⟨1,2,5⟩, ⟨2,0,4⟩] ++ spokes 0 0 1 ++ exterior

def expanded (a b c d s t u : Color) : List Edge :=
  [⟨0,1,a⟩, ⟨1,2,b⟩, ⟨2,31,c⟩, ⟨31,0,d⟩] ++ spokes s t u ++ exterior

theorem contractedStar : star contracted = true := by decide

theorem repairedStar : star (expanded 2 1 2 3 5 0 0) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem onlyRestoredSpokes :
    ∀ s t u a b c d : Color,
      star (expanded a b c d s t u) = true → s = 5 ∧ t = 0 ∧ u = 0 := by
  native_decide

#print axioms mixedWindowShapes
#print axioms contractedStar
#print axioms repairedStar
#print axioms onlyRestoredSpokes

end SquareSubdivision
