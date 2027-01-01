import Direct.RepeatPrune

/-!
# Charging the marked vertices to the read bound

A rare occurrence carries less than a prescribed fraction of all changes
in its direction. Its charge is paid in the original tree. The retained
tree therefore has popular splits even if the original test was promoted
past earlier questions.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Prune
open Cut

variable {I : Type} [DecidableEq I] [Fintype I] {M : Marking I}
  {f : Input I → Bool} {w : I → ℚ} {m D r s : ℕ} {t : DT I} {τ : ℚ}

/-- Each internal vertex receives a weight depending only on its label. -/
def weighted (w : I → ℚ) (t : DT I) := ∑ j, (occurs j t : ℚ) * w j

theorem weighted_nonneg (nonneg : ∀ j, 0 ≤ w j) (t : DT I) : 0 ≤ weighted w t :=
  sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (nonneg j)

theorem weighted_node (w : I → ℚ) (i : I) (l r : DT I) :
    weighted w (.ask i l r) = w i + (weighted w l + weighted w r) := by
  have root (j : I) : ((if i = j then (1 : ℕ) else 0) : ℚ) * w j =
      if i = j then w j else 0 := by split <;> simp
  simp only [weighted,occurs,Nat.cast_add,add_mul,root,sum_add_distrib]
  simp

theorem markedSum_le (nonneg : ∀ j, 0 ≤ w j)
    (bound : ∀ p A i, M p A i → joint f A i ≤ w i) (t : DT I) (A : Face I) (D : ℕ) :
    markedSum f M A t D ≤ weighted w t := by
  induction t generalizing M A D with
  | leaf b => exact weighted_nonneg nonneg (.leaf b)
  | ask i l r il ir =>
    cases D with
    | zero => exact weighted_nonneg nonneg (.ask i l r)
    | succ d =>
      rw [markedSum,weighted_node]
      refine add_le_add ?_ (add_le_add (il (M := side M false) (A := pin A i false) (D := d) (fun p => bound (false :: p)))
        (ir (M := side M true) (A := pin A i true) (D := d) (fun p => bound (true :: p))))
      split
      · exact bound [] A i (by assumption)
      exact nonneg i

theorem weighted_read (read : ∀ i, occurs i t ≤ r) (nonneg : ∀ j, 0 ≤ w j) :
    weighted w t ≤ (r : ℚ) * ∑ j, w j := by
  rw [weighted,mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (read j)) (nonneg j)

/-- Mark nothing when the global test is disabled. -/
def rare (f : Input I → Bool) (m D : ℕ) : Marking I :=
  fun _ A i => m < D ∧ joint f A i < joint f blank i / 2^m

def rareBound (r m D : ℕ) : ℚ := if m < D then (r : ℚ) * D / 2^m else 0

theorem rare_mass (cap : t.leaves ≤ 2^D) (read : ∀ i, occurs i t ≤ r) (m : ℕ) :
    markedSum t.run (rare t.run m D) blank t D ≤ rareBound r m D := by
  by_cases on : m < D
  · let price (i : I) := joint t.run blank i / 2^m
    have pos (j : I) : 0 ≤ price j :=
      div_nonneg (joint_nonneg _ _ _) (pow_nonneg zero_le_two _)
    have total : (∑ i, price i) ≤ (D : ℚ) / 2^m := by
      simp only [price,div_eq_mul_inv,← sum_mul]
      exact mul_le_mul_of_nonneg_right (total_joint _ cap)
        (inv_nonneg.mpr (pow_nonneg zero_le_two _))
    rw [rareBound,if_pos on,mul_div_assoc]
    exact (markedSum_le (M := rare t.run m D) pos (fun _ _ _ h => h.2.le) t blank D).trans
      ((weighted_read read pos).trans (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _)))
  rw [rareBound,if_neg on]
  have charge_zero : ∀ p A i, rare t.run m D p A i → joint t.run A i ≤ 0 :=
    fun _ _ _ h => (on h.1).elim
  simpa [weighted] using markedSum_le (w := fun _ => 0) (fun _ => le_rfl) charge_zero t blank D

def Popular (f : Input I → Bool) (τ : ℚ) (m D : ℕ) (F : Face I) (i : I) : Prop :=
  F i = none ∧ τ ≤ influence f F i ∧
  (m < D → joint f blank i / 2^m ≤ joint f F i)

theorem admits_popular (f : Input I → Bool) (τ : ℚ) (m D : ℕ) :
    Admits (Popular f τ m D) f τ (rare f m D) := by
  intro p A F i u a unmarked _ strong
  refine ⟨u.free a,strong,fun on => ?_⟩
  have ok : joint f blank i / 2^m ≤ joint f A i :=
    le_of_not_gt fun e => unmarked ⟨on,e⟩
  exact ok.trans (joint_mono _ u _)

/-- Error bound for the true witness, before estimating any statistics. -/
def witnessBound (s r m D : ℕ) (τ : ℚ) : ℚ :=
  (s : ℚ) / 2^D + rareBound r m D / 2 + D * τ / 2

theorem popular_witness (fr : Fresh t blank) (size : t.leaves ≤ s) (cap : s ≤ 2^D)
    (read : ∀ i, occurs i t ≤ r) (rate : 0 ≤ τ) (m : ℕ) :
    ∃ o, Trim t.run τ (rare t.run m D) blank blank D t o ∧
      Fresh o blank ∧ depth o ≤ D ∧ o.leaves ≤ s ∧ Supported (Popular t.run τ m D) blank o ∧
      dist t.run o.run ≤ witnessBound s r m D τ := by
  obtain ⟨o,h,fo,dep,leaves,_,_,err⟩ := skipping_tests t (rare t.run m D) D τ fr rate
  refine ⟨o,h,fo,dep,leaves.trans size,h.supported (admits_popular _ _ _ _),err.trans ?_⟩
  exact add_le_add (add_le_add
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr size) (pow_nonneg zero_le_two _))
    (div_le_div_of_nonneg_right (rare_mass (size.trans cap) read m) zero_le_two)) le_rfl

end Direct.Repetition.Prune
