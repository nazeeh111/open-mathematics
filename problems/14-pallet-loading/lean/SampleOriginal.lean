import SampleBreak
import SamplePeaks

/-! The table constraints imply the original sample test on the board,
including all nonnegative linear bounds on line profiles. -/

namespace PalletLoading.Support.Sampling
open AxisChange

variable {W H u v k l m z L p c : ℕ} {C D : ℕ → ℕ}

private theorem rational (hm : 0<m) (f : FitsInto W u v L m z) :
    Supports W u v ((z:ℝ)/m) (((L/m:ℕ):ℝ)+((L%m:ℕ):ℝ)/m) := by
  intro i j ij
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have e : i*m+j*z ≤ L/m*m+L%m := by
    rw [mul_comm (L/m),Nat.div_add_mod]
    exact f i j ij
  have g : (i:ℝ)*m+j*(z:ℝ) ≤ ((L/m:ℕ):ℝ)*m+(L%m:ℕ) := by exact_mod_cast e
  apply le_of_mul_le_mul_right _ mp
  rw [add_mul,add_mul,mul_assoc,div_mul_cancel₀ _ mp.ne',div_mul_cancel₀ _ mp.ne']
  exact g

theorem RealDemand.integral (h : RealDemand W u v k C)
    (hm : 0<m) (f : FitsInto W u v L m z) : k*z≤interpolate C m L := by
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have hr := Nat.mod_lt L hm
  have e := h _ _ _ (div_nonneg (Nat.cast_nonneg z) mp.le)
    (div_nonneg (Nat.cast_nonneg (L%m)) mp.le)
    ((div_lt_one mp).mpr (by exact_mod_cast hr)) (rational hm f)
  have g := mul_le_mul_of_nonneg_right e mp.le
  rw [mul_assoc,div_mul_cancel₀ _ mp.ne',add_mul,mul_right_comm _ (C (L/m):ℝ),
    mul_right_comm _ (C (L/m+1):ℝ),sub_mul,one_mul,div_mul_cancel₀ _ mp.ne',
    ← Nat.cast_sub hr.le] at g
  unfold interpolate
  exact_mod_cast g

theorem Upper.integral (h : Upper H u v l p c)
    (hm : 0<m) (f : FitsInto H u v L m z) : c*m+l*z≤p*L := by
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have hr := Nat.mod_lt L hm
  have e := h _ _ _ (div_nonneg (Nat.cast_nonneg z) mp.le)
    (div_nonneg (Nat.cast_nonneg (L%m)) mp.le)
    ((div_lt_one mp).mpr (by exact_mod_cast hr)) (rational hm f)
  have g := mul_le_mul_of_nonneg_right e mp.le
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ mp.ne',mul_assoc (p:ℝ),add_mul,
    div_mul_cancel₀ _ mp.ne'] at g
  have v : c*m+l*z ≤ p*(L/m*m+L%m) := by exact_mod_cast g
  rwa [mul_comm (L/m),Nat.div_add_mod] at v

private theorem leg (hu : 0<u) (cap : l≤W/u*(H/v))
    (x : RealDemand W u v k C) (y : RealDemand H u v l D)
    (b : ∀ p q, W/u≤p → H/u≤q → C p+D q≤p*q) :
    Peaks.Leg W H v u l k (fun h => C (Peaks.size W u h)) := by
  constructor
  · rw [mul_comm v k]
    exact x.integral hu (show FitsInto W u v W u v from fun _ _ e => e)
  intro h d m L _ f
  let p := Peaks.size W u h
  have hp : W/u≤p := Nat.le_add_right _ _
  have up : Upper H u v l p (C p) := by
    intro w q t hw ht lt wall
    have a := wall.floor lt
    have r : (C p:ℝ)+D q ≤ (p:ℝ)*q := by exact_mod_cast b p q hp a
    have s : (C p:ℝ)+D (q+1) ≤ (p:ℝ)*(q+1:ℝ) := by
      exact_mod_cast b p (q+1) hp (by omega)
    have g := y w q t hw ht lt wall
    linarith only [g,mul_le_mul_of_nonneg_left r (sub_nonneg.mpr lt.le),
      mul_le_mul_of_nonneg_left s ht]
  rcases eq_zero_or_pos m with rfl|pos
  · have line : d*(H/v)≤L := by
      simpa using f (H/v) 0 (by simpa [mul_comm] using Nat.div_mul_le_self H v)
    rw [zero_mul,add_zero]
    calc
      _ ≤ d*(p*(H/v)) := Nat.mul_le_mul_left d (cap.trans (Nat.mul_le_mul_right _ hp))
      _ = p*(d*(H/v)) := by ring
      _ ≤ p*L := Nat.mul_le_mul_left _ line
  · have fit : FitsInto H u v L m d := by
      intro i j good
      simpa only [add_comm,mul_comm] using f j i (by simpa only [add_comm,mul_comm] using good)
    rw [add_comm,mul_comm d l,mul_comm m]
    exact up.integral pos fit

/-- The second tile label in Peaks.Couple is the sampling unit.
Its first count therefore counts the tiles of width u. -/
theorem RealTable.original (hu : 0<u)
    (ck : k≤W/v*(H/u)) (cl : l≤W/u*(H/v)) (a : RealTable W H u v k l) :
    Peaks.Couple W H v u l k := by
  obtain ⟨C,D,b,x,y⟩ := a
  have swap (q p : ℕ) (hq : H/u≤q) (hp : W/u≤p) : D q+C p≤q*p := by
    rw [add_comm,mul_comm]
    exact b p q hp hq
  rw [mul_comm (W/v)] at ck
  exact ⟨_,_,leg hu cl x y b,leg hu ck y x swap,
    fun _ _ _ _ => b _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩

#print axioms RealDemand.integral
#print axioms Upper.integral
#print axioms RealTable.original
end PalletLoading.Support.Sampling
