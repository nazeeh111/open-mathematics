import CellInverse
import CellInvariance

/-!
The two successive inversions multiply each entry by the tile area
and retain the same unknown additive offset. Since the total number
of interior tiles is strictly smaller than the tile area, Euclidean
division reads the true slot count.
-/
namespace PalletLoading.Cells.Section

open Finset

def numerator (m n : ℕ) (R : Board) (x y : ℕ) : ℤ :=
  recoverCycle n m (fun j => recoverCycle m n (fun i => R i j) x) y

def readTable (m n : ℕ) (R : Board) (x y : ℕ) : ℤ :=
  numerator m n R x y / ((m*n : ℕ) : ℤ)

theorem cycle_scale (m n : ℕ) (f : ℕ → ℤ) (y : ℕ) (c : ℤ) :
    cycle m n (fun j => c * f j) y = c * cycle m n f y := by
  unfold cycle
  rw [mul_sum]

theorem mixed_index (m n : ℕ) (T : Board) (x y : ℕ) :
    mixed m n T (x%m) (y%n) = mixed m n T x y := by
  simp only [mixed,cycle_index]

variable {a b m n W H : ℕ} {F G : Frame} {V R T : Board} {k : ℤ}

theorem numerator_exact (pm : 0 < m) (pn : 0 < n) (cop : m.Coprime n)
    (h : ∀ i j, R (i%m) (j%n) = mixed m n T i j + k) (x y : ℕ) :
    numerator m n R x y = ((m*n : ℕ) : ℤ) * T (x%m) (y%n) + k := by
  have one (j : ℕ) :
      recoverCycle m n (fun i => R i (j%n)) x =
        n * cycle n m (T (x%m)) j + k :=
    recover_exact pm cop (f:=fun u => cycle n m (T u) j) (fun i => h i j) x
  let g := fun j => (n : ℤ) * T (x%m) j
  have two (j : ℕ) :
      recoverCycle m n (fun i => R i (j%n)) x = cycle n m g j + k := by
    unfold g
    rw [cycle_scale,one]
  unfold numerator
  rw [recover_exact pn cop.symm two y]
  simp [g,Int.ofNat_mul,mul_assoc]

theorem read_exact (pm : 0 < m) (pn : 0 < n) (cop : m.Coprime n)
    (lo : 0 ≤ k) (hi : k < ((m*n : ℕ) : ℤ))
    (h : ∀ i j, R (i%m) (j%n) = mixed m n T i j + k) :
    Agree m n (readTable m n R) T := by
  intro x hx y hy
  rw [readTable,numerator_exact pm pn cop h,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,
    add_comm,Int.add_mul_ediv_left _ _ (show ((m*n : ℕ) : ℤ) ≠ 0 by omega),
    Int.ediv_eq_zero_of_lt lo hi,zero_add]

theorem Completion.read_slots (h : Completion a b W H V F)
    (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b) (sw : W < a*b) (sh : H < a*b)
    (chosen : SidesFit a b W H G) (same : SameBoundary F G) (t : Bool) :
    Agree (other a b t) (width a b t)
      (readTable (other a b t) (width a b t) (remainder a b W H V G t))
      (slotTable a b t F) := by
  have pm : 0 < other a b t := by cases t; exact pa; exact pb
  have pn := width_pos pa pb t
  have cp : (other a b t).Coprime (width a b t) := by cases t; exact cop; exact cop.symm
  have bound := h.small pa pb sw sh (!t)
  rw [turn_other,turn_width,Nat.mul_comm] at bound
  apply read_exact pm pn cp (Int.natCast_nonneg _) (Int.ofNat_lt.mpr bound)
  intro i j
  rw [←h.convolution pa pb chosen same,mixed_index]

end PalletLoading.Cells.Section
