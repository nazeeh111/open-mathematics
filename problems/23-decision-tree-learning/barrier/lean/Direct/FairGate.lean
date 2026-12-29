import Direct.FairTable

/-! A cost certificate for the 12-bit function. Computations on the
four address coordinates use FairTable. The proof for the eight data
bits is symbolic, including early stops and mixed orders of reads. -/
open Finset UniformBarrier
noncomputable section
namespace Direct.UniformCost.Gate
set_option maxHeartbeats 1200000

def val : Pin → ℚ
  | .none => 0
  | .some v => sign v

theorem small (p : Pin) : |val p| ≤ 1 := by
  rcases p with _ | (_ | _) <;> norm_num [val,sign,abs_one]

def diff (a : Box A) (d : Box D) :=
  ∑ i, (count a i : ℚ) * val (d i)

def bill (a : Box A) (d : Box D) : ℚ :=
  fee a + ∑ i, (cap a i : ℚ) * |val (d i)|

theorem diff_abs (a : Box A) (d : Box D) :
    |diff a d| ≤ ∑ i, (count a i : ℚ) * |val (d i)| := by
  unfold diff
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro r _
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]

theorem diff_range (a : Box A) (d : Box D) : |diff a d| ≤ 16 := by
  refine (diff_abs a d).trans ?_
  calc
    _ ≤ ∑ i, (count a i : ℚ) :=
      sum_le_sum fun i _ => mul_le_of_le_one_right (Nat.cast_nonneg _) (small (d i))
    _ = 16 := by rw [← Nat.cast_sum,counts]; norm_num

theorem paid (a : Box A) (d : Box D) : 9 * |diff a d| ≤ bill a d := by
  have h : (∑ i, (restCost a i : ℚ)) ≤ (fee a : ℚ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (fee_ok a)
  refine le_trans (mul_le_mul_of_nonneg_left (diff_abs a d)
    (show (0:ℚ) ≤ 9 by norm_num)) ?_
  unfold bill
  refine le_trans ?_ (add_le_add h (le_refl _))
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have eq : (cap a i : ℚ) + (restCost a i : ℚ) = 9 * (count a i : ℚ) := by
    rw [← Nat.cast_add,cap_sum]
    norm_num
  rw [← mul_assoc,← eq,add_mul,add_comm]
  exact add_le_add (mul_le_of_le_one_right (Nat.cast_nonneg _) (small _)) (le_refl _)

theorem addr_diff (a : Box A) (d : Box D) (i : A) (h : a i = none) :
    diff (set a i false) d + diff (set a i true) d = 2 * diff a d := by
  unfold diff
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [← add_mul,← Nat.cast_add,counts_step a i h k,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]

theorem addr_bill (a : Box A) (d : Box D) (i : A) (h : a i = none) :
    bill (set a i false) d + bill (set a i true) d ≤ 2*bill a d + 64 := by
  have h₁ : (fee (set a i false) : ℚ) + fee (set a i true) ≤ 2*(fee a : ℚ)+64 := by
    exact_mod_cast fee_step a i h
  have h₂ : (∑ k, (cap (set a i false) k : ℚ)*|val (d k)|) +
      (∑ k, (cap (set a i true) k : ℚ)*|val (d k)|) ≤
         2*(∑ k, (cap a k : ℚ)*|val (d k)|) := by
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro k _
    rw [← add_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact_mod_cast cap_step a i h k
  unfold bill
  linarith only [h₁,h₂]

theorem data_diff (a : Box A) (d : Box D) (i : D) (h : d i = none) :
    diff a (set d i false) + diff a (set d i true) = 2 * diff a d := by
  unfold diff
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro k _
  by_cases e : k = i
  · subst k
    simp [set,h,val,sign]
  simp only [set,Function.update_of_ne e]
  ring

theorem data_bill (a : Box A) (d : Box D) (i : D) (h : d i = none) :
    bill a (set d i false) + bill a (set d i true) ≤ 2*bill a d + 64 := by
  have step (b : Bool) : bill a (set d i b) = bill a d + cap a i := by
    unfold bill
    rw [← add_sum_erase _ _ (mem_univ i),
        ← add_sum_erase _ (fun k => (cap a k : ℚ)*|val (d k)|) (mem_univ i)]
    have other : (∑ k ∈ univ.erase i, (cap a k : ℚ) * |val (set d i b k)|) =
        ∑ k ∈ univ.erase i, (cap a k : ℚ) * |val (d k)| := by
      refine sum_congr rfl ?_
      intro k hk
      rw [set,Function.update_of_ne (mem_erase.mp hk).1]
    rw [other]
    cases b <;> simp [set,val,h,sign,abs_one] <;> ring
  have c : (cap a i : ℚ) ≤ 32 := by exact_mod_cast cap_ok a i
  rw [step,step]
  linarith only [c]

def addrs (r : Box Index) : Box A := fun i => r (.inl i)
def data (r : Box Index) : Box D := fun i => r (.inr i)

@[simp] theorem left0 (r : Box Index) (i : A) (b : Bool) :
    addrs (set r (.inl i) b) = set (addrs r) i b := by
  funext j; simp [addrs,set,Function.update_apply]
@[simp] theorem left1 (r : Box Index) (i : A) (b : Bool) :
    data (set r (.inl i) b) = data r := by
  funext j; simp [data,set,Function.update_apply]
@[simp] theorem right0 (r : Box Index) (i : D) (b : Bool) :
    addrs (set r (.inr i) b) = addrs r := by
  funext j; simp [addrs,set,Function.update_apply]
@[simp] theorem right1 (r : Box Index) (i : D) (b : Bool) :
    data (set r (.inr i) b) = set (data r) i b := by
  funext j; simp [data,set,Function.update_apply]

theorem scaled_abs (x : ℚ) : |x / 16| = |x| / 16 := by
  rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (by norm_num : (0:ℚ) ≤ (16:ℚ)⁻¹),
    div_eq_mul_inv]

def certified : Bound gate (9/2) where
  bias r := diff (addrs r) (data r) / 16
  pay r := bill (addrs r) (data r) / 32
  nonneg := by norm_num
  bounded r := by
    rw [scaled_abs]
    linarith only [diff_range (addrs r) (data r)]
  start := by simp [diff,data,blank,val]
  initial := by
    have c : fee (addrs blank) = 0 := by decide
    simp [bill,c,data,blank,val]
  atEnd x := by
    let a := fun i : A => x (.inl i)
    change diff (full a) (full fun i : D => x (.inr i)) / 16 = sign (x (.inr (index a)))
    unfold diff
    rw [sum_eq_single (index a)]
    · simp [lookup,full,val]
    · intro d _ e
      simp [lookup,e]
    exact fun h => (h (mem_univ _)).elim
  cover r := by
    rw [scaled_abs]
    linarith only [paid (addrs r) (data r)]
  mart := by
    rintro r (i|i) h <;> simp only [left0,left1,right0,right1]
    · linarith only [addr_diff (addrs r) (data r) i h]
    · linarith only [data_diff (addrs r) (data r) i h]
  price := by
    rintro r (i|i) h <;> simp only [left0,left1,right0,right1]
    · linarith only [addr_bill (addrs r) (data r) i h]
    · linarith only [data_bill (addrs r) (data r) i h]

end Direct.UniformCost.Gate
