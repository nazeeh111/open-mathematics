import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The local linear certificate turned into a real inequality. -/
noncomputable section
namespace GTZ

abbrev Index := Fin 20
abbrev Vector20 := Index → ℝ

abbrev IVec := Index → ℤ

/-- Matrix of the determinant scores. Indices 1–9 are in row order,
10 is the determinant, and 11–19 are the corresponding cofactors. -/
def entry (i j : Index) : ℤ :=
  let a := i.val % 10
  let b := j.val % 10
  let same := i.val / 10 = j.val / 10
  if a = b then (if same then 125 else -1)
  else if a = 0 ∨ b = 0 ∨ (a-1)/3 = (b-1)/3 ∨ (a-1)%3 = (b-1)%3
  then (if same then -25 else 5)
  else (if same then 5 else -25)

def target (r : IVec) (i : Index) (s d : ℤ) (j : Index) : ℤ :=
  (if j=i then s*d*576 else 0) - (if j=0 then s*d*r i else 0)

abbrev Valid (r : IVec) (i : Index) (s d : ℤ) (w e : IVec) : Prop :=
  0 < d ∧ (∑ j, e j) ≤ 6336 * d ∧
    ∀ j, 0 ≤ w j ∧ 0 ≤ e j ∧ (r j = 0 → w j = 0) ∧ (r j ≠ 0 → e j = 0) ∧
      target r i s d j ≤ (∑ k, w k * entry k j) + e j

abbrev CertRow := ℤ × IVec × IVec
abbrev Table := Index → CertRow

abbrev Checked (r : IVec) (T : Table) (s : ℤ) : Prop :=
  ∀ i : Index, i ≠ 0 → r i ≠ 0 → Valid r i s (T i).1 (T i).2.1 (T i).2.2

abbrev KernelOnSupport (r : IVec) : Prop :=
  ∀ i : Index, r i ≠ 0 → (∑ j, entry i j * r j) = 0

def scoreAt (q : Vector20) (i : Index) : ℝ :=
  ∑ j, (entry i j : ℝ) * q j

def ActiveTest (r : IVec) (q : Vector20) (t : ℝ) : Prop :=
  q 0 = 1 ∧ (∀ i, 0 ≤ q i) ∧ (∀ i, r i = 0 → q i ≤ t^2) ∧
  (∀ i, r i ≠ 0 → scoreAt q i ≤ 0)

theorem weighted_sum (q : Vector20) (w : IVec) :
    (∑ i, (w i : ℝ) * scoreAt q i) =
    ∑ j, ((∑ i, w i * entry i j : ℤ) : ℝ) * q j := by
  simp only [scoreAt, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem target_sum (r : IVec) (i : Index) (s d : ℤ) (q : Vector20) (h : q 0 = 1) :
    (∑ j, (target r i s d j : ℝ) * q j) =
      (s : ℝ) * d * (576 * q i - r i) := by
  simp [target, sub_mul, ite_mul, Finset.sum_sub_distrib, h]
  ring

theorem dual_row {r w e : IVec} {i : Index} {s d : ℤ} {q : Vector20} {t : ℝ}
    (hw : Valid r i s d w e) (hq : ActiveTest r q t) (j : Index) :
    (target r i s d j : ℝ) * q j ≤
      ((∑ k, w k * entry k j : ℤ) : ℝ) * q j + (e j : ℝ) * t^2 :=
  have col := hw.2.2 j
  have ht : (target r i s d j : ℝ) ≤ ((∑ k, w k * entry k j : ℤ) : ℝ) + (e j : ℝ) :=
    (Int.cast_le.mpr col.2.2.2.2).trans (Int.cast_add _ _).le
  have he : (e j : ℝ) * q j ≤ (e j : ℝ) * t^2 :=
    if h : r j = 0 then
      mul_le_mul_of_nonneg_left (hq.2.2.1 j h) (Int.cast_nonneg.mpr col.2.1)
    else by simp [col.2.2.2.1 h]
  (mul_le_mul_of_nonneg_right ht (hq.2.1 j)).trans
    ((add_mul _ _ _).le.trans (add_le_add le_rfl he))

theorem dual_sum {r w e : IVec} {i : Index} {s d : ℤ} {q : Vector20} {t : ℝ}
    (hw : Valid r i s d w e) (hq : ActiveTest r q t) :
    (s : ℝ) * d * (576 * q i - r i) ≤ 6336 * d * t^2 :=
  have hwq : (∑ k, (w k : ℝ) * scoreAt q k) ≤ 0 :=
    Finset.sum_nonpos fun k _ =>
      if h : r k = 0 then by simp [(hw.2.2 k).2.2.1 h]
      else mul_nonpos_of_nonneg_of_nonpos (Int.cast_nonneg.mpr (hw.2.2 k).1) (hq.2.2.2 k h)
  have he : (∑ j, (e j : ℝ)) ≤ 6336 * (d : ℝ) := by
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat] using
      (Int.cast_le (R := ℝ)).mpr hw.2.1
  calc
    _ = _ := (target_sum r i s d q hq.1).symm
    _ ≤ _ := Finset.sum_le_sum (s := Finset.univ) (fun j _ => dual_row hw hq j)
    _ = (∑ k, (w k : ℝ) * scoreAt q k) + (∑ j, (e j : ℝ)) * t^2 := by
      rw [Finset.sum_add_distrib, weighted_sum, Finset.sum_mul]
    _ ≤ 0 + 6336 * d * t^2 := add_le_add hwq (mul_le_mul_of_nonneg_right he (sq_nonneg t))
    _ = _ := zero_add _

theorem one_side {r : IVec} {T : Table} {s : ℤ} {q : Vector20} {t : ℝ}
    (h : Checked r T s) (hq : ActiveTest r q t)
    (i : Index) (hi : i ≠ 0) (hr : r i ≠ 0) :
    (s : ℝ) * (576 * q i - r i) ≤ 6336 * t^2 :=
  have hw := h i hi hr
  have hd : 0 < ((T i).1 : ℝ) := Int.cast_pos.mpr hw.1
  le_of_mul_le_mul_left (by linarith only [dual_sum hw hq]) hd

theorem local_linear {r : IVec} {P N : Table} {q : Vector20} {t : ℝ}
    (hp : Checked r P 1) (hn : Checked r N (-1)) (base : r 0 = 576)
    (hq : ActiveTest r q t) (i : Index) (hr : r i ≠ 0) :
    |q i - (r i : ℝ) / 576| ≤ 11 * t^2 :=
  if h : i = 0 then by
    simpa [h, base, hq.1] using (show (0 : ℝ) ≤ 11*t^2 from
      mul_nonneg (by norm_num) (sq_nonneg t))
  else
    have hu := one_side hp hq i h hr
    have hl := one_side hn hq i h hr
    by
      norm_num at hu hl
      exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

end GTZ
