import Prophet58.MeshCuts
import Prophet58.MeshMass

/-! Integration over the one-choice partition telescopes for every
array. The supporting affine functions have a single switch at each knot. -/

namespace Prophet58.Mesh
noncomputable section
open Threshold

def row (T : Table) : ℕ → ℝ
  | 0 => 0
  | i+1 => T 0 i

theorem cell_eq (T : Table) (i : ℕ) :
    cell T 0 i = Mesh.line (row T (i+1)) (row T i) := by
  funext p
  cases i <;> simp [row,cell,prev,mix,Mesh.line]

namespace Cuts
variable {m : ℕ} {a : ℝ} (C : Cuts m a) {i : ℕ}

def mass (i : ℕ) := total m (C.y (i+1)) - total m (C.y i)

theorem nn (i : ℕ) : 0 ≤ C.y i := C.left.ge.trans (C.ordered (Nat.zero_le i))
theorem le_one (hi : i ≤ m+2) : C.y i ≤ 1 := (C.ordered hi).trans_eq C.right

theorem initial :
    C.mass (m+1) = 1+a := by
  have z := C.next (m+1) le_rfl
  rw [C.right,one_pow] at z
  rw [mass,total,total,C.right,one_pow]
  linarith only [z]

theorem balance (hi : i+1 ≤ m+1) :
    rejected m (C.y (i+1+1)) - rejected m (C.y (i+1)) = C.mass i := by
  unfold rejected mass total
  linarith only [C.next (i+1) hi,C.next i (by omega)]

theorem bill (T : Table) (hi : i ≤ m+1) :
    area m (C.y i) (C.y (i+1)) (cell T 0 i) =
    C.mass i * T 0 i - C.mass (i-1)*row T i := by
  rw [cell_eq,area_line]
  cases i with
  | zero => simp [mass,row]
  | succ i => rw [C.balance hi,Nat.add_sub_cancel];rfl

theorem cumulative {T : Table} {f : ℝ → ℝ} (hf : Continuous f)
    (e : ∀ i ≤ m+1, ∀ p ∈ unit, C.y i ≤ 1-p → 1-p ≤ C.y (i+1) → f p ≤ cell T 0 i p)
    (hi : i ≤ m+1) :
    area m 0 (C.y (i+1)) f ≤ C.mass i*T 0 i := by
  have h (j : ℕ) (hj : j ≤ m+1) :=
    (area_mono m (C.nn j) (C.ordered (Nat.le_succ j))
      (C.le_one (by omega)) hf (show Continuous (cell T 0 j) by rw [cell_eq];exact line_cont _ _)
      (e j hj)).trans_eq (C.bill T hj)
  induction i with
  | zero =>
    have p := h 0 (by omega)
    rw [C.left,row,mul_zero,sub_zero] at p
    exact p
  | succ i ih =>
    rw [← area_add m 0 (C.y (i+1)) _ hf]
    have p := h (i+1) hi
    rw [Nat.add_sub_cancel,row] at p
    linarith only [p,ih (by omega)]

theorem read {T : Table} {f : ℝ → ℝ} (hf : Continuous f)
    (e : ∀ i ≤ m+1, ∀ p ∈ unit, C.y i ≤ 1-p → 1-p ≤ C.y (i+1) → f p ≤ cell T 0 i p) :
    supply 0 m f ≤ (1+a)*T 0 (m+1) := by
  have h := C.cumulative hf e le_rfl
  rwa [C.right,C.initial,area_full] at h

def diff : ℕ → ℝ
  | 0 => 1
  | i+1 => C.y (i+1)*diff i

def sum : ℕ → ℝ
  | 0 => 1
  | i+1 => sum i+C.diff (i+1)

def trial : Table := fun _ => C.sum

theorem diff_nn (i : ℕ) : 0 ≤ C.diff i := by
  induction i with
  | zero => exact zero_le_one
  | succ i ih => rw [diff]; exact mul_nonneg (C.nn _) ih

theorem sum_pos (i : ℕ) : 0 < C.sum i := by
  induction i with
  | zero => exact zero_lt_one
  | succ i ih => rw [sum];exact add_pos_of_pos_of_nonneg ih (C.diff_nn _)

theorem consecutive (i : ℕ) (p : ℝ) :
    cell C.trial 0 (i+1) p-cell C.trial 0 i p = C.diff i*(C.y (i+1)-(1-p)) := by
  rw [cell_eq, cell_eq]
  cases i with
  | zero => simp [Mesh.line,row,trial,sum,diff]; ring
  | succ i =>
    simp only [Mesh.line,row,trial,sum,diff]
    ring

theorem least {p : ℝ} (hl : C.y i ≤ 1-p) (hr : 1-p ≤ C.y (i+1)) (j : ℕ) :
    cell C.trial 0 i p ≤ cell C.trial 0 j p := by
  rcases le_total i j with h|h
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      apply ih.trans
      apply sub_nonneg.mp
      rw [C.consecutive]
      exact mul_nonneg (C.diff_nn j) (sub_nonneg.mpr
        (hr.trans (C.ordered (Nat.succ_le_succ hj))))
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      apply ih.trans
      apply sub_nonpos.mp
      rw [C.consecutive]
      exact mul_nonpos_of_nonneg_of_nonpos (C.diff_nn j)
        (sub_nonpos.mpr ((C.ordered hj).trans hl))

theorem objective :
    (1+a)*C.trial 0 (m+1) ≤ supply 0 m (roof 0 (m+1) C.trial) := by
  let f := roof 0 (m+1) C.trial
  have g := C.read (T := (-1:ℝ) • C.trial)
    (show Continuous ((-1:ℝ) • f) from continuous_const.mul (roof_fixed _ _ _))
    (by
      intro i hi p _ hl hr
      obtain ⟨j,hj,b,_,eq⟩ := roof_eq 0 (m+1) C.trial p
      have z := Nat.eq_zero_of_le_zero hj
      rw [z] at eq
      change (-1:ℝ)*roof 0 (m+1) C.trial p ≤ _
      rw [cell_mul,eq]
      linarith only [C.least hl hr b])
  rw [supply_mul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul] at g
  unfold f at g
  linarith only [g]

end Cuts
end
end Prophet58.Mesh
