import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
A finite comparison for arbitrary interlacing arrays. The index i counts
future draws. The cell (i,j) is visited with i+1 draws and j slots.
The operator trans takes the exact expectation over that binary visit.
All fields and path sums in this file are constructed by recursion.
-/

namespace Prophet58.Mesh
noncomputable section

abbrev Row := ℕ → ℝ
abbrev Tape := ℕ → Row

def trans (a x : Row) (j : ℕ) : ℝ :=
  (1 - a j) * x j + a j * x (j-1)

def jump (x : Row) (j : ℕ) : ℝ := x j - x (j-1)

def field (s : Tape) : ℕ → Row
  | 0 => fun j => if j = 0 then 0 else 1
  | i+1 => trans (s i) (field s i)

def dropAt (s : Tape) : ℕ → Row
  | 0 => fun _ => 0
  | i+1 => fun j => s i j * jump (field s i) j

def defect (a s : Tape) (i j : ℕ) : ℝ :=
  (a i j - s i j) * jump (field s i) j

def rate (a s : Tape) (i j : ℕ) : ℝ :=
  a i j * jump (field s i) j

def offCell (a s : Tape) (k : ℕ) (h : ℝ) (i j : ℕ) : ℝ :=
  (a i j - (k : ℝ)*h) * field s i j

def sumPath (a : Tape) (g : Tape) (b : Row) : ℕ → Row
  | 0 => b
  | i+1 => fun j => g i j + trans (a i) (sumPath a g b i) j

def offset (a s : Tape) (k : ℕ) (h : ℝ) (n : ℕ) : Row :=
  sumPath a (offCell a s k h) (fun j => (j:ℝ)) n

def online (a s : Tape) (n : ℕ) : Row :=
  sumPath a (rate a s) (fun _ => 0) n

def coeff (k : ℕ) (h : ℝ) (i : ℕ) : ℝ := (k:ℝ) * (i:ℝ) * h

def pot (s : Tape) (k : ℕ) (h : ℝ) (i j : ℕ) : ℝ :=
  (coeff k h i - (j:ℝ)) * field s i j

def signedCell (a s : Tape) (k : ℕ) (h : ℝ) (i j : ℕ) : ℝ :=
  (k:ℝ) * h * rate a s i j + ((j:ℝ) - coeff k h (i+1)) * defect a s i j

def posCell (a s : Tape) (k : ℕ) (h : ℝ) (i j : ℕ) : ℝ :=
  (j:ℝ) * defect a s i j +
  coeff k h i * (trans (a i) (dropAt s i) j - rate a s i j)

def pot' (s : Tape) (k : ℕ) (h : ℝ) (i j : ℕ) : ℝ :=
  pot s k h i j + coeff k h i * dropAt s i j

theorem field_zero (s : Tape) (i : ℕ) : field s i 0 = 0 := by
  induction i with
  | zero => simp [field]
  | succ i ih => simp [field,trans,ih]

theorem signed_local (a s : Tape) (k : ℕ) (h : ℝ) (i j : ℕ) :
    rate a s i j - offCell a s k h i j =
    pot s k h (i+1) j - trans (a i) (pot s k h i) j +
      signedCell a s k h i j := by
  cases j with
  | zero => simp [rate,offCell,pot,signedCell,trans,defect,jump,field_zero]
  | succ j =>
    simp only [rate,offCell,pot,signedCell,trans,defect,jump,coeff,
      Nat.add_sub_cancel, Nat.succ_sub_one, Nat.cast_succ, field]
    ring

theorem positive_local (a s : Tape) (k : ℕ) (h : ℝ) (i j : ℕ) :
    rate a s i j - offCell a s k h i j =
    pot' s k h (i+1) j - trans (a i) (pot' s k h i) j +
      posCell a s k h i j := by
  rw [signed_local]
  simp only [pot',posCell,signedCell,rate,defect,coeff,trans,dropAt,Nat.cast_succ]
  ring

theorem sum_identity (a s : Tape) (k : ℕ) (h : ℝ) (z f : Tape)
    (start : ∀ j : ℕ, z 0 j = -(j:ℝ))
    (step : ∀ i j, rate a s i j - offCell a s k h i j =
      z (i+1) j - trans (a i) (z i) j + f i j)
    (n j : ℕ) :
    online a s n j - offset a s k h n j =
      z n j + sumPath a f (fun _ => 0) n j := by
  unfold online offset
  induction n generalizing j with
  | zero => simp [sumPath,start]
  | succ n ih =>
    simp only [sumPath,trans]
    have u := step n j
    simp only [trans] at u
    linear_combination u + (1 - a n j) * ih j + a n j * ih (j-1)

theorem signed_balance (a s : Tape) (k : ℕ) (h : ℝ) (n : ℕ)
    (hn : (n:ℝ) * h = 1) :
    online a s n k - offset a s k h n k =
      sumPath a (signedCell a s k h) (fun _ => 0) n k := by
  have start : ∀ j, pot s k h 0 j = -(j:ℝ) := by
    intro j
    by_cases hj : j = 0 <;> simp [pot,coeff,field,hj]
  rw [sum_identity a s k h _ _ start (signed_local a s k h)]
  simp [pot,coeff,mul_assoc,hn]

theorem positive_balance (a s : Tape) (k : ℕ) (h : ℝ) (n : ℕ)
    (hn : (n:ℝ) * h = 1) :
    online a s n k - offset a s k h n k =
      (k:ℝ) * dropAt s n k + sumPath a (posCell a s k h) (fun _ => 0) n k := by
  have start : ∀ j, pot' s k h 0 j = -(j:ℝ) := by
    intro j
    by_cases hj : j = 0 <;> simp [pot',pot,coeff,field,hj]
  rw [sum_identity a s k h _ _ start (positive_local a s k h)]
  simp [pot',pot,coeff,mul_assoc,hn]

/-- Alternate values in [0,1] in descending order, independently on each row. -/
def interlace (a s : Tape) : Prop :=
  ∀ i j, 0 ≤ s i j ∧ s i j ≤ a i j ∧ a i j ≤ 1 ∧ a (i+1) j ≤ s i j

theorem jump_step (s : Tape) (i j : ℕ) :
    jump (field s (i+1)) j =
      (1-s i j)*jump (field s i) j + s i (j-1)*jump (field s i) (j-1) := by
  simp only [jump,field,trans]
  ring

theorem jump_nonneg (a s : Tape) (ho : interlace a s) (i j : ℕ) :
    0 ≤ jump (field s i) j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simp [jump]
    | succ j =>
      unfold jump
      by_cases hj : j = 0 <;> simp [field,hj]
  | succ i ih =>
    rw [jump_step]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ((ho i j).2.1.trans (ho i j).2.2.1))
      (ih j)) (mul_nonneg (ho i (j-1)).1 (ih _))

theorem reverse_local (a s : Tape) (i j : ℕ) :
    trans (a (i+1)) (dropAt s (i+1)) j - rate a s (i+1) j =
    (s i j - a (i+1) j) * jump (field s i) j := by
  unfold rate
  rw [jump_step]
  simp only [trans,dropAt]
  ring

theorem pos_nonneg (a s : Tape) (ho : interlace a s)
    (k : ℕ) (h : ℝ) (hh : 0 ≤ h) (i j : ℕ) :
    0 ≤ posCell a s k h i j := by
  have he : 0 ≤ defect a s i j :=
    mul_nonneg (sub_nonneg.mpr (ho i j).2.1) (jump_nonneg a s ho i j)
  unfold posCell
  apply add_nonneg (mul_nonneg (Nat.cast_nonneg j) he)
  cases i with
  | zero => simp [coeff]
  | succ i =>
    rw [reverse_local]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k)
      (Nat.cast_nonneg _)) hh)
      (mul_nonneg (sub_nonneg.mpr (ho i j).2.2.2) (jump_nonneg a s ho i j))

theorem sum_nonneg (a s : Tape) (ho : interlace a s) (g : Tape)
    (hg : ∀ i j, 0 ≤ g i j) (n j : ℕ) :
    0 ≤ sumPath a g (fun _ => 0) n j := by
  induction n generalizing j with
  | zero => simp [sumPath]
  | succ n ih =>
    exact add_nonneg (hg n j)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr (ho n j).2.2.1) (ih j))
        (mul_nonneg ((ho n j).1.trans (ho n j).2.1) (ih _)))

theorem correction_nonneg (a s : Tape) (ho : interlace a s)
    (k n : ℕ) (h : ℝ) (hh : 0 ≤ h) (hn : (n:ℝ)*h = 1) :
    offset a s k h n k ≤ online a s n k := by
  rw [← sub_nonneg,positive_balance a s k h n hn]
  have hd : 0 ≤ dropAt s n k := by
    cases n with
    | zero => simp [dropAt]
    | succ i => exact mul_nonneg (ho i k).1 (jump_nonneg a s ho i k)
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg k) hd)
    (sum_nonneg a s ho _ (pos_nonneg a s ho k h hh) n k)

/-- Taking one step backward, the weighted rate can only fall toward the root.
The conditional difference contains the expected forward defect. -/
theorem rate_step (a s : Tape) (ho : interlace a s) (i j : ℕ) :
    rate a s (i+1) j + trans (a (i+1)) (defect a s i) j ≤
      trans (a (i+1)) (rate a s i) j := by
  have q := reverse_local a s i j
  have hq : 0 ≤ trans (a (i+1)) (dropAt s (i+1)) j - rate a s (i+1) j := by
    rw [q]
    exact mul_nonneg (sub_nonneg.mpr (ho i j).2.2.2) (jump_nonneg a s ho i j)
  simp only [trans,dropAt,defect,rate] at hq ⊢
  linarith only [hq]

theorem trans_mono (a s : Tape) (ho : interlace a s) (i j : ℕ)
    (u v : Row) (hu : ∀ r, u r ≤ v r) :
    trans (a i) u j ≤ trans (a i) v j :=
  add_le_add (mul_le_mul_of_nonneg_left (hu _) (sub_nonneg.mpr (ho i j).2.2.1))
    (mul_le_mul_of_nonneg_left (hu _) ((ho i j).1.trans (ho i j).2.1))

/-- Row at the last draw, propagated backward by the path transitions. -/
def finalRate (a s : Tape) : ℕ → Row
  | 0 => rate a s 0
  | i+1 => trans (a (i+1)) (finalRate a s i)

/-- Bound the total correction by retaining the first rate in the expansion.
The natural number n counts the future draws after the root decision. -/
theorem keep_end (a s : Tape) (ho : interlace a s)
    (k : ℕ) (h : ℝ) (hh : 0 ≤ h) (hc : (k:ℝ)*h ≤ 1) (n j : ℕ) :
    (k:ℝ)*h * finalRate a s n j ≤
      (k:ℝ)*h * dropAt s (n+1) j + sumPath a (posCell a s k h) (fun _ => 0) (n+1) j := by
  have hk : 0 ≤ (k:ℝ)*h := mul_nonneg (Nat.cast_nonneg k) hh
  have base : ∀ i t, (k:ℝ)*h * rate a s i t ≤
      (k:ℝ)*h * dropAt s (i+1) t + (t:ℝ)*defect a s i t := by
    intro i t
    have ht : (k:ℝ)*h * defect a s i t ≤ (t:ℝ)*defect a s i t := by
      cases t with
      | zero => simp [defect, jump]
      | succ t =>
        have ht : (1:ℝ) ≤ ((t+1:ℕ):ℝ) := by
          rw [Nat.cast_succ]
          exact le_add_of_nonneg_left (Nat.cast_nonneg t)
        exact mul_le_mul_of_nonneg_right (hc.trans ht)
          (mul_nonneg (sub_nonneg.mpr (ho i _).2.1) (jump_nonneg a s ho _ _))
    simp only [defect,rate,dropAt] at ht ⊢
    linear_combination ht
  induction n generalizing j with
  | zero =>
    simpa [finalRate,sumPath,posCell,trans,coeff] using base 0 j
  | succ i ih =>
    have back := trans_mono a s ho (i+1) j
      (fun t => (k:ℝ)*h * finalRate a s i t)
      (fun t => (k:ℝ)*h * dropAt s (i+1) t + sumPath a (posCell a s k h)
        (fun _ => 0) (i+1) t) ih
    have excess := mul_nonneg (mul_nonneg hk (Nat.cast_nonneg i))
      (show 0 ≤ trans (a (i+1)) (dropAt s (i+1)) j - rate a s (i+1) j by
        rw [reverse_local]
        exact mul_nonneg (sub_nonneg.mpr (ho i j).2.2.2) (jump_nonneg a s ho i j))
    have upper := base (i+1) j
    rw [finalRate,sumPath]
    unfold posCell at *
    simp only [trans,coeff,Nat.cast_succ] at back excess ⊢
    linear_combination back + upper + excess

theorem end_correction (a s : Tape) (ho : interlace a s)
    (k n : ℕ) (h : ℝ) (hh : 0 ≤ h) (hc : (k:ℝ)*h ≤ 1)
    (hn : ((n+1:ℕ):ℝ)*h = 1) :
    offset a s k h (n+1) k + (k:ℝ)*h*finalRate a s n k ≤ online a s (n+1) k := by
  have small : h ≤ 1 := by
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    linarith only [hn,mul_nonneg (Nat.cast_nonneg n) hh]
  have hd : 0 ≤ dropAt s (n+1) k :=
    mul_nonneg (ho n k).1 (jump_nonneg a s ho n k)
  have more := mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr small)) hd
  have H := keep_end a s ho k h hh hc n k
  have E := positive_balance a s k h (n+1) hn
  linear_combination H + more - E



/-- For at least two draws retain the root rate in addition to the last
rate. This gives a strict comparison whenever the root rate is positive. -/
theorem both_ends (a s : Tape) (ho : interlace a s)
    (k n : ℕ) (h : ℝ) (hh : 0 ≤ h) (hc : (k:ℝ)*h ≤ 1)
    (hn : ((n+2:ℕ):ℝ)*h = 1) :
    offset a s k h (n+2) k + (k:ℝ)*h*finalRate a s (n+1) k +
      (k:ℝ)*(1-h)*rate a s (n+1) k ≤ online a s (n+2) k := by
  have back := trans_mono a s ho (n+1) k
    (fun t => (k:ℝ)*h * finalRate a s n t)
    (fun t => (k:ℝ)*h * dropAt s (n+1) t + sumPath a (posCell a s k h)
      (fun _ => 0) (n+1) t) (keep_end a s ho k h hh hc n)
  have extra := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hh)
    (Nat.cast_nonneg n))
    (show 0 ≤ trans (a (n+1)) (dropAt s (n+1)) k - rate a s (n+1) k by
      rw [reverse_local]
      exact mul_nonneg (sub_nonneg.mpr (ho n k).2.2.2) (jump_nonneg a s ho n k))
  have E := positive_balance a s k h (n+2) hn
  rw [sumPath] at E
  rw [finalRate]
  have root : dropAt s (n+2) k + defect a s (n+1) k = rate a s (n+1) k := by
    unfold defect rate
    rw [dropAt]
    ring
  unfold posCell at *
  simp only [coeff,trans,Nat.cast_succ] at E back extra ⊢
  linear_combination back + extra - E - (k:ℝ) * root

theorem strict_end (a s : Tape) (ho : interlace a s)
    (k n : ℕ) (h : ℝ) (hh : 0 < h) (hc : (k:ℝ)*h ≤ 1)
    (hn : ((n+2:ℕ):ℝ)*h = 1) (hk : 0 < k)
    (ha : 0 < a (n+1) k) (hj : 0 < jump (field s (n+1)) k) :
    offset a s k h (n+2) k + (k:ℝ)*h*finalRate a s (n+1) k <
      online a s (n+2) k := by
  have lt : h < 1 := by
    simp only [Nat.cast_succ] at hn
    nlinarith [mul_nonneg (Nat.cast_nonneg n) hh.le]
  have root : 0 < (k:ℝ)*(1-h)*rate a s (n+1) k :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hk) (sub_pos.mpr lt)) (mul_pos ha hj)
  exact lt_of_lt_of_le (lt_add_of_pos_right _ root)
    (both_ends a s ho k n h hh.le hc hn)



end
end Prophet58.Mesh

#print axioms Prophet58.Mesh.field_zero
#print axioms Prophet58.Mesh.signed_local
#print axioms Prophet58.Mesh.positive_local
#print axioms Prophet58.Mesh.sum_identity
#print axioms Prophet58.Mesh.signed_balance
#print axioms Prophet58.Mesh.positive_balance
#print axioms Prophet58.Mesh.jump_step
#print axioms Prophet58.Mesh.jump_nonneg
#print axioms Prophet58.Mesh.reverse_local
#print axioms Prophet58.Mesh.pos_nonneg
#print axioms Prophet58.Mesh.sum_nonneg
#print axioms Prophet58.Mesh.correction_nonneg
#print axioms Prophet58.Mesh.rate_step
#print axioms Prophet58.Mesh.trans_mono
#print axioms Prophet58.Mesh.keep_end
#print axioms Prophet58.Mesh.end_correction
#print axioms Prophet58.Mesh.both_ends
#print axioms Prophet58.Mesh.strict_end
