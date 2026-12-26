import BitCompass
import PlacedFold
import HeightLanguage

namespace Morgan.Packed
open Comb ThreeRows.Rectangles ThreeRows.Bounded.Bits

def sheet (w : Word) := sheetAt 2 (columns w) (labels w)
def evenCol (c : Nat) := c%2 == 0
def arrow (p : Bool) (x : Nat) := p == (x == 0)

variable {w : Word} {i : Nat}

theorem at_bit (h : i < w.size) : (labels w)[i]! = digit w i := by
  rw [getElem!_pos (labels w) i (by simp [labels,h]),in_range h]
  simp [labels]

theorem even_next (c : Nat) : evenCol (c+1) = !evenCol c := by
  have t : (c+1)%2 = 0 ↔ c%2 ≠ 0 := by omega
  unfold evenCol
  by_cases e : c%2 = 0
  · simp [e,show (c+1)%2 ≠ 0 by omega]
  simp [e,t.mpr e]

theorem seam_bit (len : w.size = 3*columns w-2) (hi : i < columns w) :
    (sheet w).south 0 i = arrow (evenCol i) (mid w i) := by
  unfold sheet sheetAt
  simp only [Nat.zero_add,Nat.zero_mul,show 1 < 2 by decide,hi,and_self,if_true]
  change arrow (evenCol i) ((labels w)[2*i+(if i+1 < columns w then 1 else 0)]!) = _
  rw [at_bit (by split <;> omega)]
  by_cases h : i+1 < columns w <;> simp [mid,less,br,h]

theorem top_bit (len : w.size = 3*columns w-2) (hi : i+1 < columns w) :
    (sheet w).east 0 i = arrow (evenCol i) (north w i) := by
  have t : i < columns w - 1 := by omega
  simp [sheet,sheetAt,t,arrow,evenCol,north,at_bit (show 2*i < w.size by omega)]

theorem bottom_bit (len : w.size = 3*columns w-2) (hi : i+1 < columns w) :
    (sheet w).east 1 i = arrow (!evenCol i) (south w i) := by
  have t : i < columns w - 1 := by omega
  rw [← even_next]
  simp [sheet,sheetAt,t,arrow,evenCol,south,show 1 + i = i+1 by omega,
    at_bit (show 2*columns w - 1 + i < w.size by omega)]

private theorem square (a b x z y : Nat) (p : Bool) (ha : a ≤ 1) (hb : b ≤ 1)
    (hx : x ≤ 1) (hz : z ≤ 1) (hy : y ≤ 1) (loc : same ((x+z+a+b)%2) 1 = 1) :
    arrow (!p) b = (if (a == y) = (b == y) then !arrow p a else arrow p a) ∧
    (x == a) = (arrow p x == arrow p a) ∧
    arrow (!p) z = lowerDir (a == y) (b == y) (arrow p x) := by
  have h := (same_iff _ _).mp loc
  suffices ∀ a b x z y : Nat, a ≤ 1 → b ≤ 1 → x ≤ 1 → z ≤ 1 → y ≤ 1 →
      (x+z+a+b)%2 = 1 → ∀ p : Bool,
      arrow (!p) b = (if (a == y) = (b == y) then !arrow p a else arrow p a) ∧
      (x == a) = (arrow p x == arrow p a) ∧
      arrow (!p) z = lowerDir (a == y) (b == y) (arrow p x) from
    this a b x z y ha hb hx hz hy h p
  clear a b x z y ha hb hx hz hy h loc p
  intro a b x z y ha hb hx hz hy h
  rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;>
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;>
    rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;>
    rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl <;>
    rcases (show y = 0 ∨ y = 1 by omega) with rfl|rfl <;>
    (first | decide | omega)

theorem agreement (n : 0 < columns w) (len : w.size = 3*columns w-2)
    (ok : ∀ i, i+1 < columns w → vertex w i = 1) : Agrees (sheet w) (strip w) := by
  have t (i) (hi : i+1 < columns w) :=
    square (mid w i) (mid w (i+1)) (north w i) (south w i) (mid w 0) (evenCol i)
      (binary w _) (binary w _) (binary w _) (binary w _) (binary w _) (ok i hi)
  have lo (i) (h : i+1 < (strip w).n) : i < columns w := Nat.lt_trans (Nat.lt_succ_self _) h
  refine ⟨rfl,rfl,n,?_,?_,?_⟩
  · intro i h
    rw [seam_bit len h,seam_bit len (lo i h),even_next]
    exact (t i h).1
  · intro i h
    rw [top_bit len h,seam_bit len (lo i h)]
    exact (t i h).2.1
  intro i h
  rw [bottom_bit len h,top_bit len h]
  exact (t i h).2.2

end Morgan.Packed
