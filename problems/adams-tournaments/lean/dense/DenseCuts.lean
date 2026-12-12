import PathBridge
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Exact reductions for arc reversal in tournaments. The cycle and path sets
are the concrete ones in PathBridge. The estimates in the paper for
permanents and matrix scaling remain outside this module.
-/
open OMA.S_opg_adams_conjecture OMA.AdamBridge

namespace Adam.Dense
open Finset
noncomputable section

variable {n : ℕ}

def arcSet (adj : Fin n → Fin n → Prop) : Finset (Fin n × Fin n) := by
  classical
  exact univ.filter (fun e => adj e.1 e.2)

@[simp] theorem mem_arcSet {adj : Fin n → Fin n → Prop} (e : Fin n × Fin n) :
    e ∈ arcSet adj ↔ adj e.1 e.2 := by
  classical
  simp [arcSet]

def margin (adj : Fin n → Fin n → Prop) (e : Fin n × Fin n) : ℝ :=
  (pathCount adj e.2 e.1 : ℝ) - pathCount adj e.1 e.2 + 1

def improves (adj : Fin n → Fin n → Prop) : Prop :=
  ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

variable {adj : Fin n → Fin n → Prop}
  (hirr : ∀ i, ¬ adj i i)
  (ht : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))

include hirr ht in
theorem margin_eq (e : Fin n × Fin n) (he : e ∈ arcSet adj) :
    margin adj e = ((cycles adj).ncard : ℝ) - (cycles (reverse adj e.1 e.2)).ncard := by
  have h := gain_identity_int adj hirr ht e.1 e.2 ((mem_arcSet e).1 he)
  unfold margin
  exact_mod_cast h.symm

include hirr ht in
theorem weighted_bridge (w : Fin n × Fin n → ℝ) :
    (∑ e ∈ arcSet adj, w e * margin adj e) =
    ∑ e ∈ arcSet adj, w e *
      (((cycles adj).ncard : ℝ) - (cycles (reverse adj e.1 e.2)).ncard) := by
  apply sum_congr rfl
  intro e he
  rw [margin_eq hirr ht e he]

include hirr ht in
theorem weighted_descent (w : Fin n × Fin n → ℝ)
    (hw : ∀ e ∈ arcSet adj, 0 ≤ w e)
    (hpos : 0 < ∑ e ∈ arcSet adj, w e * margin adj e) :
    ∃ a b, adj a b ∧ 0 < w (a,b) ∧
      (cycles (reverse adj a b)).ncard < (cycles adj).ncard := by
  rw [weighted_bridge hirr ht] at hpos
  by_contra hn
  apply (not_le.mpr hpos)
  apply sum_nonpos
  intro e he
  rcases (hw e he).eq_or_lt with h | h
  · rw [← h, zero_mul]
  apply mul_nonpos_of_nonneg_of_nonpos h.le
  apply sub_nonpos.mpr
  have hge : (cycles adj).ncard ≤ (cycles (reverse adj e.1 e.2)).ncard :=
    le_of_not_gt (fun hh => hn ⟨e.1, e.2, (mem_arcSet e).1 he, h, hh⟩)
  exact_mod_cast hge

include hirr ht in
theorem weighted_iff : improves adj ↔ ∃ w : Fin n × Fin n → ℝ,
    (∀ e ∈ arcSet adj, 0 ≤ w e) ∧ 0 < ∑ e ∈ arcSet adj, w e * margin adj e := by
  classical
  constructor
  · rintro ⟨a,b,hab,hlt⟩
    have he : (a,b) ∈ arcSet adj := (mem_arcSet _).2 hab
    refine ⟨fun e => if e = (a,b) then 1 else 0, ?_, ?_⟩
    · intro e _
      dsimp only
      split <;> simp
    · simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', if_pos he]
      rw [margin_eq hirr ht _ he]
      exact sub_pos.mpr (by exact_mod_cast hlt)
  · rintro ⟨w, hw, hp⟩
    obtain ⟨a,b,hab,_,hlt⟩ := weighted_descent hirr ht w hw hp
    exact ⟨a,b,hab,hlt⟩

/-- The unnormalized skew score and its circulation projection. -/
def score (S : Fin n → Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, S i j

def proj (S : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  n * S i j - score S i + score S j

variable {S : Fin n → Fin n → ℝ}
  (hskew : ∀ i j, S i j = -S j i)

include hskew in
theorem total_score : ∑ i, score S i = 0 := by
  have eq : (∑ i, ∑ j, S i j) = -(∑ i, ∑ j, S i j) := by
    calc
      _ = ∑ i, ∑ j, -S j i := sum_congr rfl fun i _ => sum_congr rfl fun j _ => hskew i j
      _ = _ := by simp only [sum_neg_distrib]; rw [sum_comm]
  unfold score
  linarith

include hskew in
theorem row_zero (i : Fin n) : ∑ j, proj S i j = 0 := by
  simp only [proj, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, total_score hskew]
  unfold score
  ring

include hskew in
theorem col_zero (j : Fin n) : ∑ i, proj S i j = 0 := by
  calc
    _ = ∑ i, -proj S j i := by
      apply sum_congr rfl
      intro i _
      unfold proj
      rw [hskew i j]
      ring
    _ = _ := by rw [sum_neg_distrib, row_zero hskew, neg_zero]

/-- With the unnormalized score, the factor h in the paper is cleared. -/
theorem arc_weight (i j : Fin n) (hij : S i j = 1)
    (hsmall : ∀ v, |score S v| ≤ (n : ℝ) / 4) :
    (n : ℝ) / 2 ≤ proj S i j ∧ proj S i j ≤ 3 * (n : ℝ) / 2 := by
  have hi := abs_le.mp (hsmall i)
  have hj := abs_le.mp (hsmall j)
  unfold proj
  rw [hij]
  constructor <;> linarith

include hskew in
/-- Both constant-vector terms vanish, including when a or b has zero entries. -/
theorem centered (a b : Fin n → ℝ) :
    (∑ i, ∑ j, a i * proj S i j * b j) =
    ∑ i, ∑ j, (a i - 1) * proj S i j * (b j - 1) := by
  have left : (∑ i, ∑ j, proj S i j * b j) = 0 := by
    rw [sum_comm]
    simp only [← sum_mul, col_zero hskew, zero_mul, sum_const_zero]
  have right : (∑ i, ∑ j, (a i - 1) * proj S i j) = 0 := by
    simp only [← mul_sum, row_zero hskew, mul_zero, sum_const_zero]
  have change (i j : Fin n) :
      (a i - 1) * proj S i j * (b j - 1) =
      a i * proj S i j * b j - proj S i j * b j - (a i - 1) * proj S i j := by ring
  simp only [change, sum_sub_distrib, left, right, sub_zero]

end
end Adam.Dense
