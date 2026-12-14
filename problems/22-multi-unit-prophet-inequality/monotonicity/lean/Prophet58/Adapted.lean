import Prophet58.Selections

/-!
Direct formulation by measurable acceptance events. A decision at
time i is a Borel set on the product space and is constant on words
that agree through i. The budget is a pointwise bound on their count.
-/

namespace Prophet58.IID
noncomputable section
open MeasureTheory Set
open scoped Classical

abbrev Decisions (n : ℕ) := Fin n → Set (Word n)
variable {n k : ℕ} {d : Decisions n} {g : Word n → ℝ}

def spent (d : Decisions n) (w : Word n) : ℕ :=
  ∑ i, if w ∈ d i then 1 else 0

def gain (d : Decisions n) (w : Word n) : ℝ :=
  ∑ i, if w ∈ d i then w i else 0

structure Adapted (d : Decisions n) (k : ℕ) : Prop where
  borel : ∀ i, MeasurableSet (d i)
  causal : ∀ (i : Fin n) (v w : Word n), (∀ j ≤ i, v j = w j) → (v ∈ d i ↔ w ∈ d i)
  budget : ∀ w, spent d w ≤ k

theorem measurable_join (x : ℝ) : Measurable (fun w : Word n => join x w) :=
  (view n).symm.measurable.comp (measurable_const.prodMk measurable_id)

theorem measurable_prepend (w : Word n) : Measurable (fun x : ℝ => join x w) :=
  (view n).symm.measurable.comp (measurable_id.prodMk measurable_const)

@[simp] theorem join_zero (x : ℝ) (w : Word n) : join x w 0 = x := head_join _ _
@[simp] theorem join_succ (x : ℝ) (w : Word n) (i : Fin n) :
    join x w i.succ = w i := congrFun (rest_join x w) i

def after (d : Decisions (n+1)) (x : ℝ) : Decisions n :=
  fun i => (fun w : Word n => join x w) ⁻¹' d i.succ

theorem spent_step (d : Decisions (n+1)) (x : ℝ) (w : Word n) :
    spent d (join x w) = (if join x w ∈ d 0 then 1 else 0) + spent (after d x) w := by
  simp only [spent,Fin.sum_univ_succ,after,mem_preimage]

theorem gain_step (d : Decisions (n+1)) (x : ℝ) (w : Word n) :
    gain d (join x w) = (if join x w ∈ d 0 then x else 0) + gain (after d x) w := by
  simp only [gain,Fin.sum_univ_succ,after,mem_preimage,join_zero,join_succ]

namespace Adapted
theorem measurable (h : Adapted d k) : Measurable (gain d) :=
  Finset.measurable_sum _ fun i _ =>
    Measurable.ite (h.borel i) (measurable_pi_apply i) measurable_const

theorem zero (h : Adapted d 0) : gain d = fun _ => 0 := by
  funext w
  apply Finset.sum_eq_zero
  intro i hi
  have t : w ∉ d i := by
    intro a
    have b : (if w ∈ d i then 1 else 0) ≤ spent d w :=
      Finset.single_le_sum (f := fun j => if w ∈ d j then (1:ℕ) else 0)
        (fun j _ => Nat.zero_le _) hi
    rw [if_pos a] at b
    exact Nat.not_succ_le_zero 0 (b.trans (h.budget w))
  exact if_neg t

variable {e : Decisions (n+1)}
theorem head (h : Adapted e k) (x : ℝ) (w : Word n) :
    join x w ∈ e 0 ↔ join x (0 : Word n) ∈ e 0 := by
  refine h.causal _ _ _ (fun j hj => ?_)
  have t : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
  simp [t]

theorem tail (h : Adapted e k) (x : ℝ) (j : ℕ)
    (hb : ∀ w, spent (after e x) w ≤ j) : Adapted (after e x) j := by
  refine ⟨fun i => measurable_join x (h.borel i.succ),?_,hb⟩
  intro i v w p
  apply h.causal i.succ
  intro l hl
  cases l using Fin.cases with
  | zero => simp
  | succ l =>
    simp only [join_succ]
    exact p _ (Fin.succ_le_succ_iff.mp hl)

theorem online_rule (h : Adapted d k) : Online n k (gain d) := by
  induction n generalizing k with
  | zero =>
    rw [Online]
    funext
    simp [gain]
  | succ n ih =>
    cases k with
    | zero => rw [Online]; exact h.zero
    | succ k =>
      rw [Online]
      refine ⟨h.measurable,(fun x => join x (0 : Word n)) ⁻¹' d 0,
        measurable_prepend _ (h.borel _),?_,?_⟩
      · intro x hx
        change join x (0 : Word n) ∈ d 0 at hx
        have b : Adapted (after d x) k := by
          apply h.tail
          intro w
          have t := h.budget (join x w)
          rw [spent_step,if_pos ((h.head x w).mpr hx)] at t
          omega
        have u : ∀ w, join x w ∈ d 0 := fun w => (h.head x w).mpr hx
        simp only [gain_step,u,if_true,add_sub_cancel_left]
        exact ih b
      · intro x hx
        change join x (0 : Word n) ∉ d 0 at hx
        have b : Adapted (after d x) (k+1) := by
          apply h.tail
          intro w
          have t := h.budget (join x w)
          rw [spent_step] at t
          omega
        have u : ∀ w, join x w ∉ d 0 := fun w => mt (h.head x w).mp hx
        simp only [gain_step,u,if_false,zero_add]
        exact ih b

end Adapted
end
end Prophet58.IID
