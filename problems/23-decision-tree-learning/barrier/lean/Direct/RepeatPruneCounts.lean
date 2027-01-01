import Direct.RepeatPrunePath

/-!
# The two original-path reserves as actual cube counts

At the depth cutoff a word either needs another test or has reached a
leaf. At each earlier test count it once if the test was marked and the
word lies on a changing edge in the corresponding direction. Both
counters use the original run, regardless of the promoted children.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Prune
open Cut Pivot

variable {I : Type} [DecidableEq I] [Fintype I] {A F : Face I} {i : I}

theorem avg_const (c : ℚ) : avg (fun _ : Input I => c) = c := by
  rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_comm]
  exact mul_div_cancel_right₀ _ (volume_pos I).ne'

theorem restricted_add (F : Face I) (h k : Input I → ℚ) :
    restrictedAvg F (fun x => h x + k x) = restrictedAvg F h + restrictedAvg F k := by
  rw [restrictedAvg,restrictedAvg,restrictedAvg,← avg_add]
  apply congrArg avg
  funext x
  split <;> simp

theorem restricted_split (a : A i = none) (l r : Input I → ℚ) :
    restrictedAvg A (fun x => if x i then r x else l x) =
      restrictedAvg (pin A i false) l + restrictedAvg (pin A i true) r := by
  rw [restrictedAvg,restrictedAvg,restrictedAvg,← avg_add]
  apply congrArg avg
  funext x
  cases e : x i <;> simp [fits_pin a,e]

theorem conditional_split (a : A i = none) (l r : Input I → ℚ) :
    avg (fun x => if write A x i then r (write A x) else l (write A x)) =
      (avg (fun x => l (write (pin A i false) x)) +
       avg (fun x => r (write (pin A i true) x))) / 2 := by
  rw [avg_write A (fun x => if x i then r x else l x),
    avg_write (pin A i false) l,avg_write (pin A i true) r,restricted_split a,
    width_pin a,width_pin a,pow_succ]
  ring

/-- Whether the original tree on x needs another test after d answers. -/
def unfinished : DT I → ℕ → Input I → Bool
  | .leaf _, _, _ => false
  | .ask _ _ _, 0, _ => true
  | .ask i l r, d+1, x => if x i then unfinished r d x else unfinished l d x

theorem unresolved_eq (t : DT I) (d : ℕ) (fr : Fresh t A) :
    unresolved t d = avg (fun x => if unfinished t d (write A x) then 1 else 0) := by
  induction t generalizing A d with
  | leaf => simp [unresolved,unfinished,avg_const]
  | ask i l r il ir =>
    cases d with
    | zero => simp [unresolved,unfinished,avg_const]
    | succ d =>
      rw [Fresh] at fr
      have select (x : Input I) :
          (if unfinished (.ask i l r) (d+1) x then (1 : ℚ) else 0) =
            if x i then (if unfinished r d x then 1 else 0)
            else (if unfinished l d x then 1 else 0) := by
        cases e : x i <;> simp [unfinished,e]
      simp only [unresolved,il d fr.2.1,ir d fr.2.2,select]
      exact (conditional_split fr.1 (fun x => if unfinished l d x then 1 else 0)
        (fun x => if unfinished r d x then 1 else 0)).symm

/-- Number of marked questions on the original run for which x is
pivotal. In particular the two original children never both charge x. -/
def markedHits (f : Input I → Bool) : Marking I → Face I → DT I → ℕ → Input I → ℕ
  | _, _, .leaf _, _, _ => 0
  | _, _, .ask _ _ _, 0, _ => 0
  | M, A, .ask i l r, d+1, x =>
      (if M [] A i ∧ x ∈ pivots f i then 1 else 0) +
        if x i then markedHits f (side M true) (pin A i true) r d x
        else markedHits f (side M false) (pin A i false) l d x

theorem marked_root (f : Input I → Bool) (M : Marking I) (A : Face I) (i : I) :
    restrictedAvg A (fun x => if M [] A i ∧ x ∈ pivots f i then 1 else 0) =
      if M [] A i then joint f A i else 0 := by
  by_cases h : M [] A i
  · rw [if_pos h,← restricted_influence]
    simp only [h,true_and,pivots,mem_filter,mem_univ,disagree]
  simp [h,restrictedAvg,avg_const]

theorem markedSum_eq (f : Input I → Bool) (M : Marking I) (t : DT I) (d : ℕ)
    (fr : Fresh t A) :
    markedSum f M A t d = restrictedAvg A (fun x => (markedHits f M A t d x : ℚ)) := by
  induction t generalizing M A d with
  | leaf => simp [markedSum,markedHits,restrictedAvg,avg_const]
  | ask i l r il ir =>
    cases d with
    | zero => simp [markedSum,markedHits,restrictedAvg,avg_const]
    | succ d =>
      rw [Fresh] at fr
      have select (x : Input I) : (markedHits f M A (.ask i l r) (d+1) x : ℚ) =
          (if M [] A i ∧ x ∈ pivots f i then 1 else 0) +
            if x i then (markedHits f (side M true) (pin A i true) r d x : ℚ)
            else (markedHits f (side M false) (pin A i false) l d x : ℚ) := by
        rw [markedHits,Nat.cast_add]
        split <;> cases e : x i <;> simp [e]
      simp only [select,restricted_add,restricted_split fr.1,marked_root,markedSum,
        il (side M false) d fr.2.1,ir (side M true) d fr.2.2]

theorem reserve_eq (f : Input I → Bool) (M : Marking I) (t : DT I) (d : ℕ)
    (fr : Fresh t A) :
    reserve f M A t d = avg (fun x => (markedHits f M A t d (write A x) : ℚ)) / 2 := by
  rw [reserve,markedSum_eq f M t d fr,avg_write A (fun x => (markedHits f M A t d x : ℚ))]

theorem unresolved_card (t : DT I) (d : ℕ) (fr : Fresh t blank) :
    unresolved t d =
      ((univ.filter fun x => unfinished t d x = true).card : ℚ) / Fintype.card (Input I) := by
  rw [unresolved_eq t d fr,avg]
  simp only [write_blank,sum_boole]

theorem reserve_card (f : Input I → Bool) (M : Marking I) (t : DT I) (d : ℕ)
    (fr : Fresh t blank) :
    reserve f M blank t d =
      ((∑ x, markedHits f M blank t d x : ℕ) : ℚ) / Fintype.card (Input I) / 2 := by
  rw [reserve_eq f M t d fr,avg]
  simp only [write_blank,Nat.cast_sum]

/-- The sharper bound using the actual unresolved words and pivotal
counts, before the estimate by the number of leaves. -/
theorem skipping_counts (t : DT I) (M : Marking I) (D : ℕ) (τ : ℚ)
    (fr : Fresh t blank) (rate : 0 ≤ τ) :
    ∃ o, Trim t.run τ M blank blank D t o ∧ Fresh o blank ∧
      depth o ≤ D ∧ o.leaves ≤ t.leaves ∧
      ((univ.filter fun x => t.run x ≠ o.run x).card : ℚ) / Fintype.card (Input I) ≤
        ((univ.filter fun x => unfinished t D x = true).card : ℚ) / Fintype.card (Input I) +
        ((∑ x, markedHits t.run M blank t D x : ℕ) : ℚ) / Fintype.card (Input I) / 2 +
        D * τ / 2 := by
  obtain ⟨o,h,budget⟩ := skipping_aux t.run τ t M blank blank D rate fr (fun _ _ => rfl)
    (Under.refl _)
  refine ⟨o,h,h.fresh,h.depth_le,h.leaves_le,?_⟩
  rw [← dist_card,← unresolved_card t D fr,← reserve_card _ _ _ _ fr]
  simpa only [error,potential,rest_blank,dist_self,zero_add] using budget

end Direct.Repetition.Prune
