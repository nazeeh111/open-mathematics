import SwitchDecode

/-! A designated variable must take the value of the input bit.
The unmarked variables retain the original ten-stamp block. -/
namespace ThreeRows.Pins
open Encoding Stamps Transmission Ports

variable {t l : Nat}

abbrev Setting (t : Nat) := Fin t → Option Bool

def value (s : Setting t) (x : Nat) : Option Bool :=
  if h : x/10 < t then s ⟨x/10,h⟩ else none

def alter (b : Bool) (j : Nat) (ordinary : Bool) :=
  if j = 1 then b else if j = 3 then false else if j = 5 then !b else ordinary

def eastward (s : Setting t) (x : Nat) : Bool :=
  match value s x with
  | none => east t x
  | some b => alter b (x%10) (east t x)

def pin (b : Bool) (j : Nat) := alter b j (sign 2 j)

def layout (f : Formula t l) (s : Setting t) := redirected f (eastward s)

def Agrees (s : Setting t) (v : Fin t → Bool) :=
  ∀ i b, s i = some b → v i = b

def Possible (f : Formula t l) (s : Setting t) :=
  ∃ v, Models f v ∧ Agrees s v

theorem at_stamp (s : Setting t) (i : Fin t) {k : Nat} (h : k < 10) :
    value s (V i k) = s i := by
  have e : V i k / 10 = i.val := by unfold V; omega
  simp [value,e]

theorem found {s : Setting t} {x : Nat} {b : Bool} (h : value s x = some b) :
    ∃ i, s i = some b ∧ x = V i (x%10) := by
  unfold value at h
  split at h
  · exact ⟨_,h,by unfold V; dsimp; omega⟩
  · contradiction

theorem pinned {s : Setting t} {i : Fin t} {b : Bool} (on : s i = some b)
    {k : Nat} (d : k < 9) : eastward s (V i k) = pin b k := by
  unfold eastward
  rw [at_stamp _ _ (by omega),on,Switch.vmod _ (by omega),Switch.east_v _ d]
  rfl

theorem unpinned {s : Setting t} {i : Fin t} (off : s i = none)
    {k : Nat} (d : k < 10) : eastward s (V i k) = east t (V i k) := by
  simp [eastward,at_stamp s i d,off]

theorem outside (s : Setting t) {x : Nat} (d : 10*t ≤ x) :
    eastward s x = east t x := by
  simp [eastward,value,show ¬ x/10 < t by omega]

theorem order_field {s : Setting t} {x : Nat}
    (h : ¬ ∃ i b, s i = some b ∧ V i 1 ≤ x ∧ x ≤ V i 5) :
    eastward s x = east t x := by
  unfold eastward
  cases e : value s x with
  | none => rfl
  | some b =>
    obtain ⟨i,on,d⟩ := found e
    have a : ¬ (V i 1 ≤ x ∧ x ≤ V i 5) := fun r => h ⟨i,b,on,r⟩
    dsimp only
    unfold V at d a
    unfold alter
    split <;> first | omega | skip
    split <;> first | omega | skip
    split <;> first | omega | rfl

/-- The old low part is changed by an involution on four consecutive
ranks. The last four positions, the separator, and the endpoints
of the block keep their old ranks. -/
def base (b : Bool) := if b then 1 else 3

def rotate (b : Bool) (j : Nat) :=
  if base b ≤ j ∧ j < base b+4 then
    if j < base b+2 then j+2 else j-2
  else j

def row (b : Bool) (j : Nat) := vrank b (rotate b j)

def word (b : Bool) : List Nat :=
  if b then [0,1,4,3,2,9,6,7,8,5] else [0,9,4,5,6,3,2,7,8,1]

theorem list_match : ∀ b : Bool, ∀ j < 10, row b j = (word b).idxOf j := by decide +kernel

def Positive (b : Bool) :=
  (∀ j < 9, pin b j = decide (row b j < row b (j+1))) ∧
  (∀ i < 9, ∀ j < 9, i ≠ j → i%2 = j%2 →
    EvenPair (row b i,row b (i+1)) (row b j,row b (j+1)))

instance (b : Bool) : Decidable (Positive b) := by
  unfold Positive EvenPair
  infer_instance

set_option maxHeartbeats 3000000 in
theorem templates : ∀ b : Bool, Positive b := by decide +kernel

end ThreeRows.Pins
