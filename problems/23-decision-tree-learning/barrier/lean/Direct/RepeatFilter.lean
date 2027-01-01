import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-! Filtering questions in an adaptive batch.

Each index in a finite set identifies a pair of rows. Equal residual
rows can have different indices. A test with answer b kills the pair
precisely when the opposite row requires that coordinate.

The permitted set is fixed at the start. At a forbidden node we compare
the two pruned subtrees on the pairs *before* the test and take the better
one, breaking ties to the left. This gives a deterministic witness for
the score comparison. It does not require the learner to have access to
the comparison tree. -/

open Finset
namespace Direct.Repetition.Filter

variable {I R K : Type}

/-- A batch stops without predicting a label. -/
inductive Batch (I : Type) where
  | stop
  | ask (i : I) (low high : Batch I)

def Batch.depth : Batch I → ℕ
  | .stop => 0
  | .ask _ l r => max l.depth r.depth + 1

variable [DecidableEq I]

def Batch.queries : Batch I → Finset I
  | .stop => ∅
  | .ask i l r => insert i (l.queries ∪ r.queries)

/-- A coordinate may recur in disjoint subtrees. -/
def Batch.Fresh : Batch I → Prop
  | .stop => True
  | .ask i l r => i ∉ l.queries ∧ i ∉ r.queries ∧ l.Fresh ∧ r.Fresh

/-- G p true is the positive row and G p false the negative row. -/
abbrev Rows (I R : Type) := R → Bool → Finset I

def guard (G : Rows I R) (p : R) := G p true ∪ G p false

def keep (G : Rows I R) (T : Finset R) (i : I) (b : Bool) :=
  T.filter fun p => i ∉ G p (!b)

theorem keep_comm (G : Rows I R) (T : Finset R) (i : I) (b : Bool) (j : I) (c : Bool) :
    keep G (keep G T i b) j c = keep G (keep G T j c) i b :=
  filter_comm _ _ _

variable [Field K]

/-- On fresh paths the two answers have equal conditional probabilities. -/
def score (G : Rows I R) (w : R → K) : Finset R → Batch I → K
  | T, .stop => ∑ p ∈ T, w p
  | T, .ask i l r =>
      (score G w (keep G T i false) l + score G w (keep G T i true) r) / 2

def incidence (G : Rows I R) (w : R → K) (S : Finset R) (i : I) :=
  ∑ p ∈ S.filter (fun p => i ∈ guard G p), w p

theorem sum_incidence [Fintype I] (G : Rows I R) (w : R → K) (S : Finset R) :
    (∑ i, incidence G w S i) = ∑ p ∈ S, ((guard G p).card : K) * w p := by
  simp only [incidence, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp

variable [LinearOrder K]

/-- Absolute cutoff. The fractional cutoff δ uses τ = δ times the starting mass. -/
def allowed [Fintype I] (G : Rows I R) (w : R → K) (S : Finset R) (τ : K) :=
  univ.filter fun i => τ ≤ incidence G w S i

def combine (G : Rows I R) (w : R → K) (A : Finset I) (T : Finset R)
    (i : I) (l r : Batch I) : Batch I :=
  if i ∈ A then .ask i l r else if score G w T l ≤ score G w T r then l else r

def prune (G : Rows I R) (w : R → K) (A : Finset I) : Finset R → Batch I → Batch I
  | _, .stop => .stop
  | T, .ask i l r => combine G w A T i
      (prune G w A (keep G T i false) l) (prune G w A (keep G T i true) r)

/-- Every surviving query occurred in the original batch and is permitted.
No path acquires a repeated query, and depth cannot increase. -/
theorem prune_shape (G : Rows I R) (w : R → K) (A : Finset I) (T : Finset R)
    (t : Batch I) :
    (prune G w A T t).depth ≤ t.depth ∧
    (prune G w A T t).queries ⊆ t.queries ∩ A ∧
    (t.Fresh → (prune G w A T t).Fresh) := by
  induction t generalizing T with
  | stop => simp [prune, Batch.queries]
  | ask i l r il ir =>
    obtain ⟨dl, ql, fl⟩ := il (keep G T i false)
    obtain ⟨dr, qr, fr⟩ := ir (keep G T i true)
    have left : (prune G w A (keep G T i false) l).queries ⊆
        (Batch.ask i l r).queries ∩ A := by
      intro j hj
      obtain ⟨old, ok⟩ := mem_inter.mp (ql hj)
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_union_left _ old), ok⟩
    have right : (prune G w A (keep G T i true) r).queries ⊆
        (Batch.ask i l r).queries ∩ A := by
      intro j hj
      obtain ⟨old, ok⟩ := mem_inter.mp (qr hj)
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_union_right _ old), ok⟩
    rw [prune, combine]
    split
    · rename_i hi
      refine ⟨Nat.succ_le_succ (max_le_max dl dr), ?_, ?_⟩
      · rw [Batch.queries]
        exact insert_subset (mem_inter.mpr ⟨mem_insert_self _ _, hi⟩) (union_subset left right)
      · rw [Batch.Fresh, Batch.Fresh]
        rintro ⟨hl, hr, a, b⟩
        exact ⟨fun h => hl (mem_inter.mp (ql h)).1, fun h => hr (mem_inter.mp (qr h)).1,
          fl a, fr b⟩
    · split
      · exact ⟨dl.trans ((le_max_left _ _).trans (Nat.le_succ _)), left,
          fun h => fl h.2.2.1⟩
      · exact ⟨dr.trans ((le_max_right _ _).trans (Nat.le_succ _)), right,
          fun h => fr h.2.2.2⟩

variable [IsStrictOrderedRing K]

/-- Omitting one condition costs at most its incidence at the start S.
The same continuation is evaluated with and without this condition. -/
theorem score_drop (G : Rows I R) (w : R → K) (hw : ∀ p, 0 ≤ w p)
    {S T : Finset R} (sub : T ⊆ S) (i : I) (b : Bool) (t : Batch I) :
    score G w T t ≤ score G w (keep G T i b) t + incidence G w S i := by
  induction t generalizing T with
  | stop =>
    rw [score, score, keep, ← sum_filter_add_sum_filter_not T (fun p => i ∉ G p (!b)) w]
    refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hw p))
    intro p hp
    obtain ⟨hT, hit⟩ := mem_filter.mp hp
    have h := not_not.mp hit
    refine mem_filter.mpr ⟨sub hT, ?_⟩
    cases b
    · exact mem_union_left _ h
    · exact mem_union_right _ h
  | ask j l r il ir =>
    have hl := il (T := keep G T j false) ((filter_subset _ _).trans sub)
    have hr := ir (T := keep G T j true) ((filter_subset _ _).trans sub)
    rw [score, score, keep_comm G T i b j false, keep_comm G T i b j true]
    linarith only [hl, hr]

variable [Fintype I]

/-- One deterministic replacement. A forbidden question is charged once,
even if the two answers each eliminate many of the same pairs. -/
theorem combine_score (G : Rows I R) (w : R → K) (hw : ∀ p, 0 ≤ w p)
    {S T : Finset R} (sub : T ⊆ S) {τ : K} (hτ : 0 ≤ τ) (i : I) (l r : Batch I) :
    score G w T (combine G w (allowed G w S τ) T i l r) ≤
      score G w T (.ask i l r) + τ := by
  rw [combine]
  split
  · exact le_add_of_nonneg_right hτ
  · rename_i hi
    have small : incidence G w S i ≤ τ :=
      le_of_not_ge fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hl := score_drop G w hw sub i false l
    have hr := score_drop G w hw sub i true r
    rw [score]
    split
    · rename_i h
      linarith only [h, hl, hr, small]
    · rename_i h
      linarith only [not_le.mp h, hl, hr, small]

/-- The cutoff refers to the original S throughout the induction. -/
theorem prune_score (G : Rows I R) (w : R → K) (hw : ∀ p, 0 ≤ w p)
    {S T : Finset R} (sub : T ⊆ S) {τ : K} (hτ : 0 ≤ τ) (t : Batch I) :
    score G w T (prune G w (allowed G w S τ) T t) ≤
      score G w T t + (t.depth : K) * τ := by
  induction t generalizing T with
  | stop => simp [prune, Batch.depth]
  | ask i l r il ir =>
    have hl := il (T := keep G T i false) ((filter_subset _ _).trans sub)
    have hr := ir (T := keep G T i true) ((filter_subset _ _).trans sub)
    have dl := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (le_max_left l.depth r.depth)) hτ
    have dr := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (le_max_right l.depth r.depth)) hτ
    rw [prune]
    refine (combine_score G w hw sub hτ i _ _).trans ?_
    rw [score, score, Batch.depth, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    linarith only [hl, hr, dl, dr]

theorem allowed_card_mul_le (G : Rows I R) (w : R → K) (hw : ∀ p, 0 ≤ w p)
    (S : Finset R) (τ : K) :
    ((allowed G w S τ).card : K) * τ ≤ ∑ p ∈ S, ((guard G p).card : K) * w p := by
  rw [← sum_incidence, ← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum (g := incidence G w S) fun i hi => (mem_filter.mp hi).2).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
    sum_nonneg fun p _ => hw p

theorem allowed_card (G : Rows I R) (w : R → K) (hw : ∀ p, 0 ≤ w p)
    (S : Finset R) (mass : 0 < ∑ p ∈ S, w p) {δ : K} (hδ : 0 < δ)
    {L : ℕ} (width : ∀ p ∈ S, ∀ b, (G p b).card ≤ L) :
    ((allowed G w S (δ * ∑ p ∈ S, w p)).card : K) ≤ 2 * L / δ := by
  apply (le_div_iff₀ hδ).mpr
  apply le_of_mul_le_mul_right _ mass
  rw [mul_assoc, mul_sum S w ((2 : K) * L)]
  refine (allowed_card_mul_le G w hw S _).trans (sum_le_sum fun p hp => ?_)
  apply mul_le_mul_of_nonneg_right _ (hw p)
  rw [two_mul, ← Nat.cast_add]
  exact Nat.cast_le.mpr ((card_union_le _ _).trans
    (Nat.add_le_add (width p hp true) (width p hp false)))

/-- Fractional incidence filtering for one batch. Unit weights give the
pair count, and arbitrary nonnegative weights give the same guarantee. -/
theorem filter_batch (G : Rows I R) (w : R → K) (hw : ∀ p, 0 ≤ w p)
    (S : Finset R) (mass : 0 < ∑ p ∈ S, w p) {δ : K} (hδ : 0 < δ)
    {L d : ℕ} (width : ∀ p ∈ S, ∀ b, (G p b).card ≤ L)
    (t : Batch I) (fresh : t.Fresh) (depth : t.depth ≤ d) :
    let m := ∑ p ∈ S, w p
    let A := allowed G w S (δ * m)
    let u := prune G w A S t
    u.Fresh ∧ u.depth ≤ d ∧ u.queries ⊆ A ∧ (A.card : K) ≤ 2 * L / δ ∧
      score G w S u ≤ score G w S t + m * d * δ := by
  let m := ∑ p ∈ S, w p
  obtain ⟨du, qu, fu⟩ := prune_shape G w (allowed G w S (δ * m)) S t
  refine ⟨fu fresh, du.trans depth, fun _ h => (mem_inter.mp (qu h)).2,
    allowed_card G w hw S mass hδ width, ?_⟩
  have hτ := mul_nonneg hδ.le mass.le
  refine (prune_score G w hw (show S ⊆ S from fun _ h => h) hτ t).trans (add_le_add le_rfl ?_)
  rw [mul_comm (∑ p ∈ S, w p), mul_assoc, mul_comm _ δ]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr depth) hτ

end Direct.Repetition.Filter
