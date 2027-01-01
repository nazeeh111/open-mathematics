import PartitionBound
import Normalize

/-! Sharp decisions with the original real-coordinate predicate.
The parameter t in the first result is h−2 in Example 5.2. -/

namespace PalletLoading.Partition
open AxisChange Support

def width (t : ℕ) := 6*(t+2)^2+3*(t+2)+1
def height (t : ℕ) := 12*(t+2)^2+3*(t+2)-1
def short (t : ℕ) := 4*(t+2)+1
def long (t : ℕ) := 6*(t+2)+1
def total (t : ℕ) := 3*(t+2)^2+(t+2)

private theorem height_eq (t : ℕ) : height t = 12*t^2+51*t+53 := by
  unfold height
  rw [show 12*(t+2)^2+3*(t+2)=12*t^2+51*t+53+1 by ring]
  omega

theorem rows (t : ℕ) :
    FitsInto (width t) (short t) (long t) (2*1*(1+(t+1))) 1 2 := by
  intro i j fit
  have h : (i*1+j*2)*long t ≤ 2*width t := by
    refine le_trans ?_ (Nat.mul_le_mul_left 2 fit)
    have h₁ := Nat.mul_le_mul_left i (show long t ≤ 2*short t by unfold long short; omega)
    nlinarith
  have bound : 2*width t < (2*1*(1+(t+1))+1)*long t := by
    unfold width long
    nlinarith
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (h.trans_lt bound))

theorem columns (t : ℕ) :
    FitsInto (height t) (short t) (long t) (3*2*(1+(t+1))) 2 3 := by
  intro i j fit
  have h : (i*2+j*3)*long t ≤ 3*height t := by
    refine le_trans ?_ (Nat.mul_le_mul_left 3 fit)
    have h₁ := Nat.mul_le_mul_left i (show 2*long t ≤ 3*short t by unfold long short; omega)
    nlinarith
  have bound : 3*height t < (3*2*(1+(t+1))+1)*long t := by
    rw [height_eq]
    unfold long
    nlinarith
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (h.trans_lt bound))

theorem family (t n : ℕ) :
    RealPacks (width t) (height t) (short t) (long t) n ↔ n≤total t := by
  have main := exact_count (a:=short t) (b:=long t) (W:=width t) (H:=height t)
    (p:=2) (q:=1) (r:=3) (s:=2) (X:=1) (Y:=t+1) (Z:=1) (T:=t+1)
    (by unfold short; omega) (by unfold long; omega) (by decide) (by omega) rfl
    (by unfold long short; omega) (by unfold long short; omega)
    (by unfold width short long; ring) (by rw [height_eq]; unfold short long; ring)
    (rows t) (columns t) n
  rw [main]
  unfold total
  ring_nf

/-- Affine scaling and arbitrary leftover strips at the upper walls. -/
theorem original (t n g A B : ℕ) (hg : 0<g) (x : A/g = width t) (y : B/g = height t) :
    RealPacks A B (g*short t) (g*long t) n ↔ n≤total t := by
  rw [normalize_factor hg (dvd_mul_right _ _) (dvd_mul_right _ _),x,y,
    Nat.mul_div_cancel_left _ hg,Nat.mul_div_cancel_left _ hg]
  exact family t n

theorem thirty (n : ℕ) : RealPacks 64 116 13 19 n ↔ n≤30 := family 1 n

/-- The two upper tests of Example 6.2. In the first, multiplying
horizontal prices by 5 and vertical prices by 3 gives a common
modulus 15 for the two selected sides. -/
theorem loss {n : ℕ} (fit : RealPacks 13 14 3 5 n) : n≤11 := by
  obtain ⟨o,_,C⟩ := compatible (by decide : 0<3) (by decide : 0<5) fit
  have h₁ := C 40 42 10 15 9 15 15 (by decide)
    (by intro i j g; omega) (by intro i j g; omega) (Or.inl dvd_rfl) (Or.inr dvd_rfl)
  have h₂ := C 13 4 3 5 1 1 1 (by decide)
    (by intro i j g; omega) (by intro i j g; omega) (Or.inl (one_dvd _)) (Or.inr dvd_rfl)
  have eq : PalletLoading.Lines.bar 40 42 15 = 15 := by decide
  rw [eq] at h₁
  have := split o
  omega

private def boxes : Fin 11 → ℕ × ℕ × ℕ × ℕ
  | 0 => (0,0,5,3)
  | 1 => (0,3,3,5)
  | 2 => (0,9,3,5)
  | 3 => (3,8,5,3)
  | 4 => (3,11,5,3)
  | 5 => (4,3,3,5)
  | 6 => (5,0,5,3)
  | 7 => (7,3,3,5)
  | 8 => (8,8,5,3)
  | 9 => (8,11,5,3)
  | 10 => (10,0,3,5)

set_option maxHeartbeats 1400000 in
theorem eleven (n : ℕ) : RealPacks 13 14 3 5 n ↔ n≤11 := by
  refine ⟨loss, fun h => subcount ?_ h⟩
  apply real_iff_nat.mpr
  refine ⟨fun i => (boxes i).2.2.1,fun i => (boxes i).2.2.2,
    fun i => (boxes i).1, fun i => (boxes i).2.1, ?_, ?_, ?_⟩ <;> decide

#print axioms rows
#print axioms columns
#print axioms family
#print axioms original
#print axioms thirty
#print axioms loss
#print axioms eleven

end PalletLoading.Partition
