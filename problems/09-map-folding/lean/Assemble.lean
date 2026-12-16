import SlotCut
import ScaleSlots

/-!
The physical edges in pass coordinates. A slot contains one piece in
each pass. A cut has 3p connectors, one for each row and pass. At the
two outer ends only the designated neighbors are joined. All pages are
already in the global convention. The input functions here use only the
program, never the order selected as a solution.
-/

namespace ThreeRows.Lift
open Transmission Shape

structure Cell where
  s : Nat
  i : Nat
  a : Nat
  deriving DecidableEq, Repr

def widthAt (f : Program) (s i : Nat) := (actual f s i).south.length

def internal (f : Program) (s i : Nat) : List Arrow :=
  (Panel.mk [actual f s i] 0).edges.map fun e =>
    if style f s != up && e.page < 2 then { e with page := 1 - e.page } else e

def F (f : Program) (s i t : Nat) : Cell := ⟨s,i,t * widthAt f s i⟩
def B (f : Program) (s i t : Nat) : Cell := ⟨s,i,t * widthAt f s i + (widthAt f s i - 1)⟩
def endCell (f : Program) (left : Bool) (i t : Nat) :=
  if left then F f 0 i t else B f (finish f) i t

def mirrorRow (left : Bool) (t : Nat) := (t%2 == left.toNat)

def lowPass (f : Program) (i t : Nat) :=
  if mirrorRow (i%2 == 1) t then f.dst i else f.src i

def highPass (f : Program) (i t : Nat) :=
  if mirrorRow (i%2 == 1) t then f.src i else f.dst i

def IsCell (f : Program) (v : Cell) :=
  v.s ≤ finish f ∧ v.i < f.p ∧ v.a < 3 * widthAt f v.s v.i

inductive Hinge (f : Program) : Cell → Cell → Nat → Prop where
  | piece {s i : Nat} (hs : s ≤ finish f) (hi : i < f.p) {e : Arrow}
      (he : e ∈ internal f s i) :
      Hinge f ⟨s,i,e.a⟩ ⟨s,i,e.b⟩ e.page
  | cut {s i t : Nat} (hs : s < finish f) (hi : i < f.p) (ht : t < 3) :
      Hinge f (B f s i t) (F f (s+1) i t) (lastPage (style f s))
  | turn {i t : Nat} (hi : i+1 < f.p) (ht : t < 3) :
      Hinge f (endCell f (i%2 == 1) (lowPass f i t) t)
        (endCell f (i%2 == 1) (highPass f i t) t) 1

abbrev Stack := Cell → Nat

structure Valid (f : Program) (w : Stack) : Prop where
  strict : ∀ x y, IsCell f x → IsCell f y → w x = w y → x = y
  directs : ∀ x y p, Hinge f x y p → w x < w y
  pages : ∀ x y u v p, Hinge f x y p → Hinge f u v p →
    ¬ (w x < w u ∧ w u < w y ∧ w y < w v)

noncomputable def assemble (f : Program) (r : Rank) (cap : Nat) : Stack := fun v =>
  v.s * (252*cap) + place (choose f r v.s v.i) cap (r v.i) v.a

variable {f : Program} {r : Rank} {cap : Nat}

def Bound (f : Program) (r : Rank) (cap : Nat) := ∀ i < f.p, r i < cap

theorem exists_bound (f : Program) (r : Rank) : ∃ cap, Bound f r cap := by
  have aux (n : Nat) : ∃ cap, ∀ i < n, r i < cap := by
    induction n with
    | zero => exact ⟨1,fun _ h => False.elim (by omega)⟩
    | succ n ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨k+r n+1,?_⟩
      intro i hi
      by_cases h : i = n
      · subst i; omega
      · have := hk i (by omega)
        omega
  exact aux f.p

theorem in_piece (f : Program) (r : Rank) (s i) :
    internal f s i = edges (choose f r s i) := by
  simp only [internal,edges,actual_block,choose_shape]

theorem width_piece (f : Program) (r : Rank) (s i) :
    widthAt f s i = width (choose f r s i) := by
  simp only [widthAt,width,actual_block]

theorem terminal_cells {s i t} (hs : s ≤ finish f) (hi : i < f.p) (ht : t < 3) :
    IsCell f (F f s i t) ∧ IsCell f (B f s i t) := by
  let c := choose f (fun _ => 0) s i
  have e := (within c).2.2 t ht
  simp only [IsCell,F,B,hs,hi,true_and,width_piece f (fun _ => 0)]
  exact e

theorem earlier_slot (bd : Bound f r cap) {x y} (hx : IsCell f x)
    (hy : IsCell f y) (lt : x.s < y.s) : assemble f r cap x < assemble f r cap y := by
  have cell (u : Cell) (h : IsCell f u) :
      place (choose f r u.s u.i) cap (r u.i) u.a < 252*cap := by
    have size := h.2.2
    rw [width_piece f r] at size
    have info := (within (choose f r u.s u.i)).1 _ size
    exact packed (bd _ h.2.1) info.1 info.2
  exact (pack_lt (cell x hx) (cell y hy)).mpr (.inl lt)

theorem shift {p q i j u v} (ok : Adequate p q i j u v) (k : Nat) :
    Adequate p q i j (fun n => k + u n) (fun n => k + v n) := by
  simpa only [Adequate, Nat.add_left_cancel_iff, Nat.add_lt_add_iff_left] using ok

/-- All orders and exposure properties used to connect two slots. -/
structure Placed (f : Program) (r : Rank) (w : Stack) : Prop where
  later : ∀ {x y}, IsCell f x → IsCell f y → x.s < y.s → w x < w y
  pair : ∀ {s i j}, s ≤ finish f → i < f.p → j < f.p →
    Adequate (choose f r s i) (choose f r s j) (r i) (r j)
      (fun x => w ⟨s,i,x⟩) (fun y => w ⟨s,j,y⟩)

theorem assembled (check : PairChecks) (ok : FeasibleReading f r) (bd : Bound f r cap) :
    Placed f r (assemble f r cap) := by
  refine ⟨earlier_slot bd, ?_⟩
  intro s i j hs hi hj
  exact shift (adequate check (permitted ok hs hi hj) (bd i hi) (bd j hj)) (s*(252*cap))

end ThreeRows.Lift
