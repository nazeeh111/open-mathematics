import Prophet58.Strict

/-!
Capacity/rejection coordinates for finite separation. The coordinate
(j,b) represents j+1 slots and b rejections. The whole forced suffix
is represented by one constant line, with one unit per remaining draw.
-/

namespace Prophet58.Threshold
noncomputable section
open Set

abbrev Index (k M : ℕ) := Fin (k+1) × Fin (M+1)

def prev (D : Table) : Table
  | 0, _ => 0
  | j+1, b => D j b

def cell (D : Table) (j : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => D j 0 / ((j:ℝ)+1)
  | b+1, q => D j (b+1) - mix q (prev D j (b+1)) (D j b)

def matrix (f : ℝ → ℝ) : Table := fun j b => dp f (j+1+b) (j+1)

def roof (k M : ℕ) (D : Table) (q : ℝ) :=
  Finset.univ.inf' (Finset.univ_nonempty (α := Index k M))
    fun a => cell D a.1 a.2 q

def Under (k M : ℕ) (D : Table) (f : ℝ → ℝ) :=
  ∀ j ≤ k, ∀ b ≤ M, ∀ q ∈ unit, f q ≤ cell D j b q

variable {k M i j b : ℕ} {q a : ℝ} {f g : ℝ → ℝ} {D T : Table}

theorem cell_add (D T : Table) (j b : ℕ) (q : ℝ) :
    cell (D+T) j b q = cell D j b q + cell T j b q := by
  cases j <;> cases b <;> simp only [cell,prev,Pi.add_apply,mix] <;> ring

theorem cell_mul (D : Table) (c : ℝ) (j b : ℕ) (q : ℝ) :
    cell (c • D) j b q = c * cell D j b q := by
  cases j <;> cases b <;> simp only [cell,prev,Pi.smul_apply,smul_eq_mul,mix] <;> ring

theorem cell_cont (j b : ℕ) :
    Continuous (fun x : Table × ℝ => cell x.1 j b x.2) := by
  cases j <;> cases b <;> simp only [cell,prev,mix] <;> fun_prop

theorem roof_cont (k M : ℕ) :
    Continuous (fun x : Table × ℝ => roof k M x.1 x.2) := by
  exact Continuous.finset_inf'_apply
    (f := fun a : Index k M => fun x : Table × ℝ => cell x.1 a.1 a.2 x.2)
    Finset.univ_nonempty fun a _ => cell_cont _ _

theorem roof_fixed (k M : ℕ) (D : Table) : Continuous (roof k M D) :=
  (roof_cont k M).comp (continuous_const.prodMk continuous_id)

theorem roof_le (D : Table) (hj : j ≤ k) (hb : b ≤ M) (q : ℝ) :
    roof k M D q ≤ cell D j b q := by
  let a : Index k M := (⟨j,by omega⟩,⟨b,by omega⟩)
  exact Finset.inf'_le (fun v : Index k M => cell D v.1 v.2 q) (Finset.mem_univ a)

theorem roof_under (k M : ℕ) (D : Table) : Under k M D (roof k M D) :=
  fun _ hj _ hb q _ => roof_le D hj hb q

theorem roof_eq (k M : ℕ) (D : Table) (q : ℝ) :
    ∃ j ≤ k, ∃ b ≤ M, roof k M D q = cell D j b q := by
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty (α := Index k M)) (fun v => cell D v.1 v.2 q)
  exact ⟨_,Nat.le_of_lt_succ v.1.isLt,_,Nat.le_of_lt_succ v.2.isLt,hv⟩

theorem Under.le (h : Under k M D f) (hq : q ∈ unit) : f q ≤ roof k M D q := by
  obtain ⟨j,hj,b,hb,e⟩ := roof_eq k M D q
  exact (h j hj b hb q hq).trans_eq e.symm

theorem Under.add (h : Under k M D f) (t : Under k M T g) :
    Under k M (D+T) (f+g) := by
  intro j hj b hb q hq
  rw [cell_add]
  exact add_le_add (h _ hj _ hb _ hq) (t _ hj _ hb _ hq)

theorem Under.smul (h : Under k M D f) {c : ℝ} (hc : 0 ≤ c) :
    Under k M (c • D) (c • f) := by
  intro j hj b hb q hq
  rw [cell_mul]
  exact mul_le_mul_of_nonneg_left (h _ hj _ hb _ hq) hc

theorem prev_matrix (f : ℝ → ℝ) (j b : ℕ) :
    prev (matrix f) j b = dp f (j+b) j := by
  cases j
  · simp [prev,slot_zero]
  · rfl

theorem cell_matrix (f : ℝ → ℝ) (j b : ℕ) (q : ℝ) :
    cell (matrix f) j (b+1) q = line (dp f) (j+1+b) j q := by
  rw [cell,prev_matrix,show j+(b+1)=j+1+b by omega]
  rfl

theorem attain (hf : Continuous f) :
    ∃ a ∈ unit, ∀ q ∈ unit, f q ≤ f a :=
  isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf.continuousOn

theorem forced_cell (hf : Continuous f) (ha : a ∈ unit)
    (hm : ∀ q ∈ unit, f q ≤ f a) (j : ℕ) (q : ℝ) :
    cell (matrix f) j 0 q = f a := by
  rw [cell,matrix,Nat.add_zero,enough hf ha hm _ _ le_rfl,Nat.cast_succ,
    mul_div_cancel_left₀ _ (by positivity)]

theorem supports (hf : Continuous f) (k M : ℕ) : Under k M (matrix f) f := by
  intro j _ b _ q hq
  cases b with
  | zero =>
    obtain ⟨a,ha,hm⟩ := attain hf
    rw [forced_cell hf ha hm]
    exact hm q hq
  | succ b =>
    rw [cell_matrix,line]
    exact le_sub_iff_add_le.mpr (lower hf _ _ hq)

theorem Under.dominates (h : Under k M D f) (hf : Continuous f) (hj : j ≤ k) (hb : b ≤ M) :
    matrix f j b ≤ D j b := by
  induction b generalizing j with
  | zero =>
    obtain ⟨a,ha,hm⟩ := attain hf
    have u := h j hj 0 hb a ha
    rw [cell,le_div_iff₀ (by positivity),mul_comm] at u
    rw [matrix,Nat.add_zero,enough hf ha hm _ _ le_rfl,Nat.cast_succ]
    exact u
  | succ b ih =>
    induction j with
    | zero =>
      obtain ⟨q,hq,eq,_⟩ := attains hf (dp f (0+1+b) 0) (dp f (0+1+b) (0+1))
      have u := h 0 hj (b+1) hb q hq
      rw [cell,prev] at u
      rw [matrix,Nat.add_succ,dp,eq,reward,slot_zero]
      exact le_trans (add_le_add le_rfl (mix_mono hq.1 hq.2 le_rfl (ih hj (by omega))))
        (le_sub_iff_add_le.mp u)
    | succ j hj' =>
      obtain ⟨q,hq,eq,_⟩ := attains hf (dp f (j+1+1+b) (j+1))
        (dp f (j+1+1+b) (j+1+1))
      have u := h (j+1) hj (b+1) hb q hq
      rw [cell,prev] at u
      have v := hj' (by omega)
      rw [matrix,show j+1+(b+1)=j+1+1+b by omega] at v
      rw [matrix,Nat.add_succ,dp,eq,reward]
      exact le_trans (add_le_add le_rfl (mix_mono hq.1 hq.2 v (ih hj (by omega))))
        (le_sub_iff_add_le.mp u)

theorem matrix_box (hf : Continuous f) (ha : a ∈ unit) (hp : 0 < f a)
    (hj : j ≤ k) (hb : b ≤ M) : matrix f j b ∈ Icc 0 (matrix f k M) :=
  box hf ha hp (by omega) (by omega)

theorem root_pos (hf : Continuous f) (ha : a ∈ unit) (hp : 0 < f a) (k M : ℕ) :
    0 < matrix f k M := by
  rw [matrix,show k+1+M=k+M+1 by omega]
  exact positive hf ha hp _ _

end
end Prophet58.Threshold
