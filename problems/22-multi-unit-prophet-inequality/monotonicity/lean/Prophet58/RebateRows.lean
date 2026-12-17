import Prophet58.RebateEncode

/-! Recover the shape constraints and the four price tests from each
verified row. The affine continuation reduces the unbounded spatial
tail to the rightmost vertex. -/
namespace Prophet58.Rebate
noncomputable section
open Pair hiding diff
open Strip (convex diff frac frac_nn frac_le chord through knot interp_at interp_shift weighted evalTime conv_time temporal)

variable {a b : Slice} {j i t k : ℕ} {g : ℝ}

theorem recover (l : List Jump) (h : testRow a b t j k l = true)
    (hl : k ≤ i) (hu : i ≤ width) : ∃ v, point a b t j i v = true := by
  induction l generalizing k with
  | nil =>
    simp only [testRow,beq_iff_eq] at h
    omega
  | cons v l ih =>
    rw [testRow,Bool.and_eq_true] at h
    rcases hl.eq_or_lt with e|e
    · exact ⟨v,e ▸ h.1⟩
    exact ih h.2 e

structure Tests (t : ℕ) (a b : Slice) (j i : ℕ) (v : Jump) : Prop where
  inc : atNode a j i ≤ atNode b j i
  fst : 2*atNode a j (i+1) ≤ atNode a j i+atNode a j (i+2)
  snd : 2*atNode b j (i+1) ≤ atNode b j i+atNode b j (i+2)
  step : v.allowed (clock t j i) = true
  fee : dual a j i v.g (atNode b j i-atNode a j i) = true
  fee' : dual b j i v.g (atNode b j i-atNode a j i) = true
  flat : dual a j i 0 (atNode b j i-atNode a j i) = true
  flat' : dual b j i 0 (atNode b j i-atNode a j i) = true

theorem verified.tests (h : verified t a b) (hj : 1 ≤ j) (hu : j ≤ 4) (hi : i ≤ width) :
    ∃ v, Tests t a b j i v := by
  obtain ⟨e,he⟩ := h
  simp only [test,Bool.and_eq_true] at he
  obtain ⟨v,hv⟩ : ∃ v, point a b t j i v = true := by
    rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl
    · exact recover e.low he.1.1.1 (Nat.zero_le _) hi
    · exact recover e.mid he.1.1.2 (Nat.zero_le _) hi
    · exact recover e.high he.1.2 (Nat.zero_le _) hi
    · exact recover e.last he.2 (Nat.zero_le _) hi
  simp only [point,ordered,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,ho⟩,ho'⟩,hs⟩,hf⟩,hf'⟩,hh⟩,hh'⟩ := hv
  exact ⟨v,ha,ho,ho',hs,hf,hf',hh,hh'⟩

theorem discrete (a : Slice) (j i : ℕ)
    (h : 2*atNode a j (i+1) ≤ atNode a j i+atNode a j (i+2)) :
    diff (sample a j) i ≤ diff (sample a j) (i+1) := by
  have u : (2:ℝ)*atNode a j (i+1) ≤ atNode a j i+(atNode a j (i+2):ℝ) := by
    exact_mod_cast h
  norm_num [diff,sample,unit]
  linarith only [u]

theorem extend_eq (l : List ℕ) (hi : width ≤ i) :
    extend l i = extend l width + (unit/H)*(i-width) := by
  simp [extend,min_eq_right hi]

def slope (j : ℕ) : ℝ := if j=0 then 0 else 1/16

theorem tail (a : Slice) (j : ℕ) (hi : width ≤ i) :
    sample a j i = sample a j width + ((i:ℝ)-width)*slope j := by
  rcases j with _|j
  · simp [sample,atNode,slope]
  have h : atNode a (j+1) i = atNode a (j+1) width+(unit/H)*(i-width) := by
    rcases j with _|_|_|j
    · exact extend_eq _ hi
    · exact extend_eq _ hi
    · exact extend_eq _ hi
    · exact extend_eq _ hi
  rw [sample,h,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hi]
  norm_num [slope,unit,H,sample]
  ring

theorem tail_diff (a : Slice) (j : ℕ) (hi : width ≤ i) :
    diff (sample a j) i = slope j := by
  rw [diff,tail a j (show width ≤ i+1 by omega),tail a j hi,Nat.cast_add_one]
  ring

theorem verified.conv (h : verified t a b) (hu : j ≤ 4) :
    convex (sample a j) ∧ convex (sample b j) := by
  have r (i : ℕ) :
      diff (sample a j) i ≤ diff (sample a j) (i+1) ∧
      diff (sample b j) i ≤ diff (sample b j) (i+1) := by
    by_cases z : j=0
    · simp [diff,sample,z,atNode]
    rcases le_total i width with hi|hi
    · obtain ⟨v,hv⟩ := h.tests (by omega : 1 ≤ j) hu hi
      exact ⟨discrete _ _ _ hv.fst,discrete _ _ _ hv.snd⟩
    simp only [tail_diff a j hi,tail_diff b j hi,
      tail_diff a j (show width ≤ i+1 by omega),tail_diff b j (show width ≤ i+1 by omega),
      le_refl,and_self]
  exact ⟨monotone_nat_of_le_succ fun i => (r i).1,monotone_nat_of_le_succ fun i => (r i).2⟩

theorem tail_interp (a : Slice) (j : ℕ) (hi : width ≤ i) (hx : 0 ≤ g) :
    interp (sample a j) (i+g) =
    sample a j width + ((i:ℝ)+g-width)*slope j := by
  have h : width ≤ i+⌊g⌋₊ := by omega
  rw [interp_shift _ i hx,← diff,tail_diff a j h,tail a j h,Nat.cast_add,frac]
  ring

theorem cap_form (a : Slice) (hj : 1 ≤ j) (i : ℕ) (hg : g ≤ 16) :
    form (sample a (j-1)) (sample a j) i g ≤
    form (sample a (j-1)) (sample a j) (min i width) g := by
  rcases le_total i width with hi|hi
  · rw [min_eq_left hi]
  have hx := sub_nonneg.mpr hg
  have e : slope (j-1) ≤ slope j := by
    unfold slope
    rw [if_neg (show j ≠ 0 by omega)]
    split <;> norm_num
  rw [min_eq_right hi,form,form,tail_interp a (j-1) hi hx,
    tail_interp a (j-1) le_rfl hx,tail_diff a j hi,tail_diff a j le_rfl,tail a j hi]
  linarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr
    (Nat.cast_le.mpr hi : (width:ℝ) ≤ i))]

theorem cap_step (a b : Slice) (j i : ℕ) :
    sample b j i - sample a j i =
    sample b j (min i width) - sample a j (min i width) := by
  rcases le_total i width with hi|hi
  · rw [min_eq_left hi]
  rw [min_eq_right hi,tail a j hi,tail b j hi]
  ring

end
end Prophet58.Rebate
