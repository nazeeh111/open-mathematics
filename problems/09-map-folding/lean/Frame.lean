import Assemble

/-!
Checking the placement of a finite window in a symbolic pass grid.
A frame describes the whole pieces met by a window, including the
pieces supplying just one column. Its names are cells, never ranks.
-/

namespace ThreeRows.Frames
open Lift Transmission

instance : Inhabited Cell := ⟨⟨0,0,0⟩⟩

def piece : Block → Piece
  | .G => .upright
  | .g => .reflected
  | .X => .x
  | .Y => .y
  | .Z => .zx
  | _ => .upright

structure Frame where
  arms : List (List Block)
  cropFirst : Bool := false
  cropLast : Bool := false
  reflect : Bool := false
  odd : Bool := false
  join : Option Bool := none -- true at right

def Frame.span (b : Frame) := b.arms[0]!.length
def Frame.part (b : Frame) (i s : Nat) := piece (b.arms[i]!)[s]!
def Frame.width (b : Frame) (i s : Nat) := Lift.width (b.part i s)
def Frame.startCol (b : Frame) (i s : Nat) :=
  if b.cropFirst && s == 0 then b.width i s - 1 else 0
def Frame.cols (b : Frame) (i s : Nat) :=
  if (b.cropFirst && s == 0) || (b.cropLast && s+1 == b.span) then 1 else b.width i s
def Frame.axis (b : Frame) (i n : Nat) :=
  ((List.range n).map (b.cols i)).sum

def Frame.row (b : Frame) (r : Nat) := if b.reflect then 2-r else r

def Frame.cells (b : Frame) : List Cell :=
  (List.range b.arms.length).flatMap fun i =>
    [0,1,2].flatMap fun r =>
      (List.range b.span).flatMap fun s =>
        (List.range (b.cols i s)).map fun c =>
          ⟨s,i,b.row r * b.width i s + b.startCol i s + c⟩

def Frame.node (b : Frame) (v : Nat) := b.cells.toArray[v]!

/-- Partial inverse, used only to prove injectivity. -/
def Frame.decode (b : Frame) (x : Cell) :=
  let d := b.width x.i x.s
  ((List.range x.i).map (fun i => 3 * b.axis i b.span)).sum +
    b.row (x.a / d) * b.axis x.i b.span + b.axis x.i x.s +
      (x.a % d - b.startCol x.i x.s)

def Frame.page (b : Frame) (p : Nat) :=
  if p < 2 then (if b.odd then 1-p else p) else (if b.reflect then 5-p else p)

def endPoint (right : Bool) (i r : Nat) : Cell :=
  if right then ⟨1,i,7*r+6⟩ else ⟨0,i,7*r⟩

def endLow (right : Bool) (r : Nat) := if r%2 = right.toNat then 0 else 1
def endHigh (right : Bool) (r : Nat) := if r%2 = right.toNat then 1 else 0

def Frame.member (b : Frame) (x : Cell) :=
  x.s < b.span ∧ x.i < b.arms.length ∧ x.a < 3 * b.width x.i x.s

instance (b x) : Decidable (Frame.member b x) := by unfold Frame.member; infer_instance

/-- Index of the canonical candidate for an edge inside one piece. -/
def tryEdge (p : Piece) (e : Arrow) :=
  let c := min e.a e.b % width p
  let r := min e.a e.b / width p
  let offset := if e.page < 2 then 3*c+r else 3*(width p-1)+2*c+r
  (edges p).toArray[offset]? = some e

instance (p e) : Decidable (tryEdge p e) := by unfold tryEdge; infer_instance

theorem found {p e} (h : tryEdge p e) : e ∈ edges p := by
  unfold tryEdge at h
  apply Array.mem_toArray.mp
  exact Array.mem_of_getElem? h

def Frame.has (b : Frame) (x y : Cell) (p : Nat) : Prop :=
  (x.i = y.i ∧ x.s = y.s ∧ tryEdge (b.part x.i x.s) ⟨x.a,y.a,p⟩) ∨
  (x.i = y.i ∧ x.s+1 = y.s ∧ p = lastPage (shape (b.part x.i x.s)) ∧
    ∃ r < 3, x.a = back (b.part x.i x.s) r ∧ y.a = front (b.part y.i y.s) r) ∨
  (p = 1 ∧ ∃ d : Bool, b.join = some d ∧
    ∃ r < 3, x = endPoint d (endLow d r) r ∧ y = endPoint d (endHigh d r) r)

instance (b x y p) : Decidable (Frame.has b x y p) := by unfold Frame.has; infer_instance

def Frame.sound (b : Frame) (q : Test) : Prop :=
  (∀ x < q.size, b.member (b.node x) ∧ b.decode (b.node x) = x) ∧
  ∀ e ∈ q.edges,
    b.member (b.node e.a) ∧ b.member (b.node e.b) ∧
      b.has (b.node e.a) (b.node e.b) (b.page e.page)

instance (b q) : Decidable (Frame.sound b q) := by unfold Frame.sound; infer_instance

/-- Translate relative passage numbers and slot numbers to the map. -/
def shift (k : Nat) (names : Nat → Nat) (x : Cell) : Cell := ⟨k+x.s,names x.i,x.a⟩

structure Sits (b : Frame) (f : Program) (k : Nat) (names : Nat → Nat) : Prop where
  bound : ∀ s < b.span, k+s ≤ finish f
  inside : ∀ i < b.arms.length, names i < f.p
  apart : ∀ i < b.arms.length, ∀ j < b.arms.length, names i = names j → i = j
  block : ∀ i < b.arms.length, ∀ s < b.span,
    actual f (k+s) (names i) = Lift.block (b.part i s)
  shape : ∀ i < b.arms.length, ∀ s < b.span,
    style f (k+s) = Lift.shape (b.part i s)
  joined : ∀ d, b.join = some d → ∀ r < 3,
    Hinge f (shift k names (endPoint d (endLow d r) r))
      (shift k names (endPoint d (endHigh d r) r)) 1

variable {b : Frame} {f : Program} {k : Nat} {names : Nat → Nat}

theorem Sits.width (u : Sits b f k names) {s i} (hs : s < b.span) (hi : i < b.arms.length) :
    widthAt f (k+s) (names i) = Lift.width (b.part i s) := by
  simp only [widthAt,Lift.width,u.block i hi s hs]

theorem Sits.internal (u : Sits b f k names) {s i} (hs : s < b.span) (hi : i < b.arms.length) :
    Lift.internal f (k+s) (names i) = edges (b.part i s) := by
  simp only [Lift.internal,edges,u.block i hi s hs,u.shape i hi s hs]

theorem Sits.cell (u : Sits b f k names) {x} (h : b.member x) :
    IsCell f (shift k names x) := by
  refine ⟨u.bound _ h.1,u.inside _ h.2.1,?_⟩
  simp only [shift,u.width h.1 h.2.1]
  exact h.2.2

theorem Sits.unique (u : Sits b f k names) {x y} (hx : b.member x) (hy : b.member y)
    (e : shift k names x = shift k names y) : x = y := by
  simp only [shift, Cell.mk.injEq, Nat.add_left_cancel_iff] at e
  have ij := u.apart _ hx.2.1 _ hy.2.1 e.2.1
  cases x; cases y
  simp_all

theorem Sits.hinge (u : Sits b f k names) {x y p} (hx : b.member x)
    (hy : b.member y) (h : b.has x y p) :
    Hinge f (shift k names x) (shift k names y) p := by
  rcases x with ⟨s,i,a⟩
  rcases y with ⟨t,j,c⟩
  simp only [Frame.member] at hx hy
  unfold Frame.has at h
  dsimp only at h
  rcases h with ⟨rfl,rfl,e⟩|⟨rfl,rfl,rfl,r,hr,rfl,rfl⟩|⟨rfl,d,hd,r,hr,e,g⟩
  · have e' := found e
    rw [← u.internal hx.1 hx.2.1] at e'
    exact .piece (u.bound _ hx.1) (u.inside _ hx.2.1) e'
  · have last := u.bound _ hy.1
    have edge := Hinge.cut (f := f) (s := k+s) (by omega) (u.inside _ hx.2.1) hr
    simp only [B,F,u.shape i hx.2.1 s hx.1,u.width hx.1 hx.2.1,
      Nat.add_assoc, u.width hy.1 hy.2.1] at edge
    exact edge
  · rw [e,g]
    exact u.joined d hd r hr

end ThreeRows.Frames
