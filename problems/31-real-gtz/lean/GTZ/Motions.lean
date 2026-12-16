import GTZ
import GTZ.Reindex

/-!
Signed row and column operations on the nine entries and their ten
higher minors. The permutations below act on labels, not on signs.
The kernel checks the coefficient table and the cofactor identities.
-/

noncomputable section
namespace GTZ

structure Motion where
  e : Equiv.Perm Index
  fix : e 0 = 0
  coeff : ∀ i j, entry (e i) (e j) = entry i j
  act : Vector20 → Vector20
  magnitude : ∀ p i, |act p i| = |p (e i)|
  valid : ∀ p, Coordinates p → Coordinates (act p)

namespace Motion

def refl : Motion :=
  ⟨Equiv.refl _, rfl, fun _ _ => rfl, id, fun _ _ => rfl, fun _ h => h⟩

/-- Apply the motion on the left, then the one on the right. -/
def thenDo (m n : Motion) : Motion where
  e := n.e.trans m.e
  fix := (congrArg m.e n.fix).trans m.fix
  coeff := fun i j => (m.coeff (n.e i) (n.e j)).trans (n.coeff i j)
  act := fun p => n.act (m.act p)
  magnitude := fun p i => (n.magnitude (m.act p) i).trans (m.magnitude p (n.e i))
  valid := fun p h => n.valid _ (m.valid p h)

def actOn (e : Index → Index) (s : Index → Bool) (p : Vector20) (i : Index) : ℝ :=
  if s i then -p (e i) else p (e i)

abbrev IndexCheck (e : Index → Index) :=
  e 0 = 0 ∧ (∀ i, e (e i) = i) ∧ ∀ i j, entry (e i) (e j) = entry i j

def make (e : Index → Index) (s : Index → Bool) (ok : IndexCheck e)
    (v : ∀ p, Coordinates p → Coordinates (actOn e s p)) : Motion where
  e := ⟨e, e, ok.2.1, ok.2.1⟩
  fix := ok.1
  coeff := ok.2.2
  act := actOn e s
  magnitude := fun p i => by simp [actOn, apply_ite abs]
  valid := v

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def turnIndex : Index → Index := ![0, 1, 4, 7, 2, 5, 8, 3, 6, 9, 10, 11, 14, 17, 12, 15, 18, 13, 16, 19]
def turnSign : Index → Bool := fun _ => false

theorem turnValid (p : Vector20) (h : Coordinates p) :
    Coordinates (actOn turnIndex turnSign p) where
  one := h.one
  c11 := show p 11 = p 5 * p 9 - p 8 * p 6 from by
    rw [h.c11]
    ring
  c12 := show p 14 = p 8 * p 3 - p 2 * p 9 from by
    rw [h.c21]
    ring
  c13 := show p 17 = p 2 * p 6 - p 5 * p 3 from by
    rw [h.c31]
    ring
  c21 := show p 12 = p 7 * p 6 - p 4 * p 9 from by
    rw [h.c12]
    ring
  c22 := show p 15 = p 1 * p 9 - p 7 * p 3 from by
    rw [h.c22]
    ring
  c23 := show p 18 = p 4 * p 3 - p 1 * p 6 from by
    rw [h.c32]
    ring
  c31 := show p 13 = p 4 * p 8 - p 7 * p 5 from by
    rw [h.c13]
    ring
  c32 := show p 16 = p 7 * p 2 - p 1 * p 8 from by
    rw [h.c23]
    ring
  c33 := show p 19 = p 1 * p 5 - p 4 * p 2 from by
    rw [h.c33]
    ring
  det :=
    show p 10 = p 1 * p 11 + p 4 * p 14 + p 7 * p 17 from by
      rw [h.det, h.c11, h.c12, h.c13, h.c21, h.c31]
      ring

def turn : Motion :=
  make turnIndex turnSign (by decide +kernel) turnValid

def row12Index : Index → Index := ![0, 4, 5, 6, 1, 2, 3, 7, 8, 9, 10, 14, 15, 16, 11, 12, 13, 17, 18, 19]
def row12Sign : Index → Bool := fun i => decide (i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19)

theorem row12Valid (p : Vector20) (h : Coordinates p) :
    Coordinates (actOn row12Index row12Sign p) where
  one := h.one
  c11 := show -p 14 = p 2 * p 9 - p 3 * p 8 from by
    rw [h.c21]
    ring
  c12 := show -p 15 = p 3 * p 7 - p 1 * p 9 from by
    rw [h.c22]
    ring
  c13 := show -p 16 = p 1 * p 8 - p 2 * p 7 from by
    rw [h.c23]
    ring
  c21 := show -p 11 = p 6 * p 8 - p 5 * p 9 from by
    rw [h.c11]
    ring
  c22 := show -p 12 = p 4 * p 9 - p 6 * p 7 from by
    rw [h.c12]
    ring
  c23 := show -p 13 = p 5 * p 7 - p 4 * p 8 from by
    rw [h.c13]
    ring
  c31 := show -p 17 = p 5 * p 3 - p 6 * p 2 from by
    rw [h.c31]
    ring
  c32 := show -p 18 = p 6 * p 1 - p 4 * p 3 from by
    rw [h.c32]
    ring
  c33 := show -p 19 = p 4 * p 2 - p 5 * p 1 from by
    rw [h.c33]
    ring
  det :=
    show -p 10 = p 4 * -p 14 + p 5 * -p 15 + p 6 * -p 16 from by
      rw [h.det, h.c11, h.c12, h.c13, h.c21, h.c22, h.c23]
      ring

def row12 : Motion :=
  make row12Index row12Sign (by decide +kernel) row12Valid

def row23Index : Index → Index := ![0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11, 12, 13, 17, 18, 19, 14, 15, 16]
def row23Sign : Index → Bool := fun i => decide (i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19)

theorem row23Valid (p : Vector20) (h : Coordinates p) :
    Coordinates (actOn row23Index row23Sign p) where
  one := h.one
  c11 := show -p 11 = p 8 * p 6 - p 9 * p 5 from by
    rw [h.c11]
    ring
  c12 := show -p 12 = p 9 * p 4 - p 7 * p 6 from by
    rw [h.c12]
    ring
  c13 := show -p 13 = p 7 * p 5 - p 8 * p 4 from by
    rw [h.c13]
    ring
  c21 := show -p 17 = p 3 * p 5 - p 2 * p 6 from by
    rw [h.c31]
    ring
  c22 := show -p 18 = p 1 * p 6 - p 3 * p 4 from by
    rw [h.c32]
    ring
  c23 := show -p 19 = p 2 * p 4 - p 1 * p 5 from by
    rw [h.c33]
    ring
  c31 := show -p 14 = p 2 * p 9 - p 3 * p 8 from by
    rw [h.c21]
    ring
  c32 := show -p 15 = p 3 * p 7 - p 1 * p 9 from by
    rw [h.c22]
    ring
  c33 := show -p 16 = p 1 * p 8 - p 2 * p 7 from by
    rw [h.c23]
    ring
  det :=
    show -p 10 = p 1 * -p 11 + p 2 * -p 12 + p 3 * -p 13 from by
      rw [h.det, h.c11, h.c12, h.c13]
      ring

def row23 : Motion :=
  make row23Index row23Sign (by decide +kernel) row23Valid

def minusRowIndex : Index → Index := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
def minusRowSign : Index → Bool := fun i => decide (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 10 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19)

theorem minusRowValid (p : Vector20) (h : Coordinates p) :
    Coordinates (actOn minusRowIndex minusRowSign p) where
  one := h.one
  c11 := h.c11
  c12 := h.c12
  c13 := h.c13
  c21 := show -p 14 = -p 3 * p 8 - -p 2 * p 9 from by
    rw [h.c21]
    ring
  c22 := show -p 15 = -p 1 * p 9 - -p 3 * p 7 from by
    rw [h.c22]
    ring
  c23 := show -p 16 = -p 2 * p 7 - -p 1 * p 8 from by
    rw [h.c23]
    ring
  c31 := show -p 17 = -p 2 * p 6 - -p 3 * p 5 from by
    rw [h.c31]
    ring
  c32 := show -p 18 = -p 3 * p 4 - -p 1 * p 6 from by
    rw [h.c32]
    ring
  c33 := show -p 19 = -p 1 * p 5 - -p 2 * p 4 from by
    rw [h.c33]
    ring
  det :=
    show -p 10 = -p 1 * p 11 + -p 2 * p 12 + -p 3 * p 13 from by
      rw [h.det, h.c11, h.c12, h.c13]
      ring

def minusRow : Motion :=
  make minusRowIndex minusRowSign (by decide +kernel) minusRowValid

def row13 := (row12.thenDo row23).thenDo row12
def col12 := (turn.thenDo row12).thenDo turn
def col23 := (turn.thenDo row23).thenDo turn
def col13 := (turn.thenDo row13).thenDo turn
def negRow3 := (row13.thenDo minusRow).thenDo row13
def negCol3 := (turn.thenDo negRow3).thenDo turn

end Motion
end GTZ
