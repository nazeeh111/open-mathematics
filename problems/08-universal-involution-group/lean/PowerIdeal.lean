import PowerDomain

/-!
The finite ideal calculation uses explicit lists of monomials and
XOR rows. The degree bound of an equation is read from its expanded
left side. Independently, a weight-nine proof supplies the equation
as a combination of coordinate polynomials of the square.
-/

namespace UniversalInvolutionGroup.PC.Power.Ideal

open Grid

abbrev Mon := List Index
abbrev Row := List Mon
abbrev Vector := Index → Bool
abbrev Cols := Index → Nat

def deg : Mon → Nat
  | [] => 0
  | i :: s => table.weight i + deg s

def mono (x : Vector) : Mon → Bool
  | [] => true
  | i :: s => x i && mono x s

/-- A multiplier need not be nonempty. The base mask is the square
coordinate (or the one polynomial for the row side). -/
def times (a : Cols) : Mon → Nat → Nat
  | [], z => z
  | i :: s, z => a i &&& times a s z

def row (x : Vector) : Row → Bool
  | [] => false
  | m :: s => mono x m ^^ row x s

def product (a : Cols) : Mon → Nat
  | [] => 0
  | [i] => a i
  | i :: j :: s => a i &&& product a (j :: s)

def packed (a : Cols) : Row → Nat
  | [] => 0
  | m :: s => product a m ^^^ packed a s

def degree : Row → Nat
  | [] => 0
  | m :: s => max (deg m) (degree s)

def regular (s : Row) : Bool := s.all (fun m => !m.isEmpty)

theorem mono_degree (m : Mon) :
    Form table.weight (deg m) (fun x => mono x m) := by
  induction m with
  | nil => exact .one
  | cons i m ih => exact .prod (.var i) ih

theorem row_degree (s : Row) :
    Form table.weight (degree s) (fun x => row x s) := by
  induction s with
  | nil => exact .zero _
  | cons m s ih =>
    exact .xor (.lift (mono_degree m) (Nat.le_max_left _ _)) (.lift ih (Nat.le_max_right _ _))

theorem times_bit (a : Cols) (k z : Nat) (m : Mon) :
    (times a m z).testBit k = (mono (bit a k) m && z.testBit k) := by
  induction m with
  | nil => simp [times,mono]
  | cons i s ih => simp [times,mono,bit, Nat.testBit_and, ih, Bool.and_assoc]

theorem product_bit (a : Cols) (k : Nat) (m : Mon) (h : m ≠ []) :
    (product a m).testBit k = mono (bit a k) m := by
  induction m with
  | nil => contradiction
  | cons i s ih =>
    cases s with
    | nil => simp [product,mono,bit]
    | cons j s =>
      rw [product, Nat.testBit_and, ih (by simp)]
      rfl

theorem packed_bit (a : Cols) (k : Nat) (s : Row) (h : regular s = true) :
    (packed a s).testBit k = row (bit a k) s := by
  induction s with
  | nil => simp [packed,row]
  | cons m s ih =>
    simp only [regular, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hm : m ≠ [] := by intro e; simp [e] at h
    rw [packed, Nat.testBit_xor, product_bit a k m hm, ih h.2]
    rfl

abbrev Witness := List (Index × Mon)

def scalar (q x : Vector) : Witness → Bool
  | [] => false
  | (i,m) :: s => (mono x m && q i) ^^ scalar q x s

def combine (q a : Cols) : Witness → Nat
  | [] => 0
  | (i,m) :: s => times a m (q i) ^^^ combine q a s

def cost : Witness → Nat
  | [] => 0
  | (i,m) :: s => max (deg m + table.weight i) (cost s)

theorem combine_bit (q a : Cols) (k : Nat) (s : Witness) :
    (combine q a s).testBit k = scalar (bit q k) (bit a k) s := by
  induction s with
  | nil => simp [combine,scalar]
  | cons u s ih =>
    obtain ⟨i,m⟩ := u
    rw [combine, Nat.testBit_xor, times_bit, ih]
    rfl

variable {A : Type} (C : Coordinates table A)

def squareOf (x : Vector) : Vector := fun i => sqBit C i (input x)
def IsRoot (x : Vector) : Prop := ∀ i, squareOf C x i = false

theorem scalar_degree (s : Witness) :
    Form table.weight (cost s) (fun x => scalar (squareOf C x) x s) := by
  induction s with
  | nil => exact .zero _
  | cons u s ih =>
    obtain ⟨i,m⟩ := u
    exact .xor (.lift (.prod (mono_degree m) (square_form C i)) (Nat.le_max_left _ _))
      (.lift ih (Nat.le_max_right _ _))

theorem scalar_zero (s : Witness) (x : Vector) (hx : IsRoot C x) :
    scalar (squareOf C x) x s = false := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    obtain ⟨i,m⟩ := u
    simp [scalar, hx i, ih]

def Vanishes (s : Row) : Prop :=
  ∀ x, Compatible marksBefore x → IsRoot C x → row x s = false

def tests (a q : Cols) (s : Row) (w : Witness) : Bool :=
  degree s ≤ 9 && cost w ≤ 9 && regular s && packed a s == combine q a w

structure GridData where
  a : Cols
  q : Cols
  spans : ∀ x, Compatible marksBefore x → charge table.weight x letters ≤ 9 →
    ∃ k, bit a k = x
  squares : ∀ {A : Type} (C : Coordinates table A) (k : Nat), squareOf C (bit a k) = bit q k

theorem tests_sound (G : GridData) (s : Row) (w : Witness)
    (ok : tests G.a G.q s w = true) : Vanishes C s := by
  simp only [tests, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨ds,dw⟩,good⟩,eq⟩ := ok
  have all (x : Vector) (hx : Compatible marksBefore x) (c : charge table.weight x letters ≤ 9) :
      row x s = scalar (squareOf C x) x w := by
    obtain ⟨k,rfl⟩ := G.spans x hx c
    rw [← packed_bit G.a k s good, eq, combine_bit, G.squares]
  intro x hx root
  have he := sparse_interpolation (P := Compatible marksBefore)
    (fun _ y h => Compatible.down h y) letters nd_letters
    (.lift (row_degree s) ds) (.lift (scalar_degree C w) dw) all x hx
  exact he.trans (scalar_zero C w x root)

#print axioms tests_sound

end UniversalInvolutionGroup.PC.Power.Ideal
