import Lean

/-! Arithmetic and traversal certificates for the two fifteen-site disks.
All evaluations are checked by kernel reduction. The passage to meshes
and the geometric realization over an arbitrary hull are written proofs. -/
namespace CollarDisk

set_option maxRecDepth 16000
set_option maxHeartbeats 0

structure Pt where
  x : Int
  y : Int
  z : Int

def point (flat : Bool) : Nat → Pt
  | 0 => ⟨0,0,0⟩
  | 1 => ⟨15,0,5⟩
  | 2 => ⟨30,0,0⟩
  | 3 => ⟨0,30,0⟩
  | 4 => ⟨0,15,4⟩
  | 5 => ⟨17,4,8⟩
  | 6 => ⟨10,5,9⟩
  | 7 => ⟨13,8,10⟩
  | 8 => ⟨17,7,8⟩
  | 9 => ⟨13,13,8⟩
  | 10 => ⟨4,10,8⟩
  | 11 => ⟨8,11,10⟩
  | 12 => ⟨12,11,10⟩
  | 13 => ⟨7,16,9⟩
  | 14 => ⟨4,16,if flat then 9 else 8⟩
  | _ => ⟨0,0,0⟩

structure Face where
  a : Nat
  b : Nat
  c : Nat
  deriving Inhabited, DecidableEq, BEq

def sides (t : Face) : List (Nat × Nat) := [(t.a,t.b),(t.b,t.c),(t.c,t.a)]
def sites (t : Face) := [t.a,t.b,t.c]

def table : List Face := [
    ⟨1,2,5⟩, ⟨1,6,0⟩, ⟨1,5,6⟩, ⟨5,7,6⟩,
    ⟨5,8,7⟩, ⟨5,2,8⟩, ⟨2,9,8⟩, ⟨2,3,9⟩,
    ⟨0,10,4⟩, ⟨0,6,10⟩, ⟨6,11,10⟩, ⟨6,7,11⟩,
    ⟨7,12,11⟩, ⟨7,8,12⟩, ⟨8,9,12⟩, ⟨9,13,12⟩,
    ⟨9,3,13⟩, ⟨3,14,13⟩, ⟨3,4,14⟩, ⟨4,10,14⟩,
    ⟨10,11,14⟩, ⟨11,13,14⟩, ⟨11,12,13⟩]

def sub (p q : Pt) : Pt := ⟨p.x-q.x, p.y-q.y, p.z-q.z⟩
def cross (p q : Pt) : Pt :=
  ⟨p.y*q.z-p.z*q.y,p.z*q.x-p.x*q.z,p.x*q.y-p.y*q.x⟩
def dot (p q : Pt) : Int := p.x*q.x+p.y*q.y+p.z*q.z

def normal (P : Nat → Pt) (t : Face) : Pt :=
  cross (sub (P t.b) (P t.a)) (sub (P t.c) (P t.a))

def slack (P : Nat → Pt) (t : Face) (i : Nat) : Int :=
  dot (normal P t) (sub (P t.a) (P i))

def rim := [(0,1),(1,2),(2,3),(3,4),(4,0)]
def arcs := table.flatMap sides

theorem disk_data :
    table.length = 23 ∧
    (∀ f ∈ table, (sites f).Nodup ∧ ∀ i ∈ sites f, i < 15) ∧
    arcs.Nodup ∧
    (∀ e ∈ rim, e ∈ arcs ∧ e.swap ∉ arcs) ∧
    (∀ e ∈ arcs, e ∈ rim ∨ e.swap ∈ arcs) := by
  decide +kernel

theorem projections :
    (∀ t ∈ table, 0 < (normal (point false) t).z) ∧
    (table.map (fun t => (normal (point false) t).z)).sum = 900 := by
  decide +kernel

theorem strict_support :
    ∀ t ∈ table, ∀ i ∈ List.range 15,
      i ∉ sites t → 6 ≤ slack (point false) t i := by
  decide +kernel

def four (t : Face) (i : Nat) : Prop :=
  ∀ j ∈ [11,12,13,14], j ∈ i :: sites t

instance (t : Face) (i : Nat) : Decidable (four t i) := by
  unfold four
  infer_instance

theorem polygon_support :
    ∀ t ∈ table, ∀ i ∈ List.range 15, i ∉ sites t →
      0 ≤ slack (point true) t i ∧
      (slack (point true) t i = 0 ↔ four t i) := by
  decide +kernel

def bases := table.filter (fun t => !(sites t).contains 0)
def route (i : Nat) : Face := bases[i]?.getD default

def meets (s t : Face) : Bool :=
  ((sites s).filter (sites t).contains).length == 2

def follows : List Nat → Bool
  | a :: b :: xs => meets (route a) (route b) && follows (b :: xs)
  | _ => true

def port (i j : Nat) : Prop := (i+1,i+2) ∈ sides (route j)
instance (i j : Nat) : Decidable (port i j) := by
  unfold port
  infer_instance

def Passage (i j : Nat) (L : List Nat) : Prop :=
  L.Nodup ∧ L.length = 20 ∧ bases.length = 20 ∧
  (∀ t ∈ L, t < 20) ∧ follows L = true ∧
  port i (L.headD 20) ∧ port j (L.getLast?.getD 20)

instance (i j : Nat) (L : List Nat) : Decidable (Passage i j L) := by
  unfold Passage
  infer_instance

theorem passage01 : Passage 0 1
    [0,1,2,3,4,5,11,10,9,8,7,17,16,15,14,18,19,12,13,6] := by
  decide +kernel

theorem passage02 : Passage 0 2
    [0,1,2,3,4,5,6,13,14,18,19,12,11,10,9,8,7,17,16,15] := by
  decide +kernel

theorem passage12 : Passage 1 2
    [6,5,4,0,1,2,3,10,11,12,13,14,18,19,9,8,7,17,16,15] := by
  decide +kernel

def fullTable := bases ++ table.filter (fun t => (sites t).contains 0)

def fullRoute (i : Nat) := fullTable[i]?.getD default

def hops : List Nat → Bool
  | a :: b :: xs => meets (fullRoute a) (fullRoute b) && hops (b :: xs)
  | _ => true

def Complete (i j : Nat) (L : List Nat) : Prop :=
  L.Nodup ∧ L.length = 23 ∧ fullTable.length = 23 ∧
  (∀ t ∈ L, t < 23) ∧ hops L = true ∧
  (i+1,i+2) ∈ sides (fullRoute (L.headD 23)) ∧
  (j+1,j+2) ∈ sides (fullRoute (L.getLast?.getD 23))

instance (i j : Nat) (L : List Nat) : Decidable (Complete i j L) := by
  unfold Complete
  infer_instance

theorem full01 : Complete 0 1
    [0,1,20,22,21,16,15,14,13,12,11,10,9,19,18,17,7,8,2,3,4,5,6] := by
  decide +kernel

theorem full02 : Complete 0 2
    [0,1,20,22,21,16,17,7,8,2,3,4,5,6,13,12,11,10,9,19,18,14,15] := by
  decide +kernel

theorem full12 : Complete 1 2
    [6,5,11,10,9,19,12,13,14,18,17,7,8,2,3,4,0,1,20,22,21,16,15] := by
  decide +kernel

#print axioms full01
#print axioms full02
#print axioms full12
#print axioms disk_data
#print axioms projections
#print axioms strict_support
#print axioms polygon_support
#print axioms passage01
#print axioms passage02
#print axioms passage12
end CollarDisk
