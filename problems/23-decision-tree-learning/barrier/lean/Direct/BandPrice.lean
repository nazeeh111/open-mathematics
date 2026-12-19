import Direct.BandRows
import Direct.BandPosterior
import Direct.BandGuard
import Direct.BandPredict

/-! Finite comparison between uniform prediction, exceptional path mass and the number of leaves. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Band
set_option maxHeartbeats 1900000

variable {I : Type} [DecidableEq I] [Fintype I]
  {L : ℕ} {M : ℤ} {f : Input I → Bool} {C B : Finset (Input I)}
  {T : UniformBarrier.Tree I}

def score (a b : Bool) : ℤ := if a = b then 1 else -1

/-- Twice uniform advantage, without dividing by the cardinality. -/
def gain (T : UniformBarrier.Tree I) (f : Input I → Bool) :=
  ∑ x, score (T.run x) (f x)

/-- On leaves not wholly in the exceptional set B, the absolute mean
of the sign of f is at most 1/M. -/
def SmallBias (f : Input I → Bool) (B : Finset (Input I)) (M : ℤ) :
    Finset (Input I) → UniformBarrier.Tree I → Prop
  | C, .leaf _ => C ⊆ B ∨ ∀ a : Bool, M*(∑ x ∈ C, score a (f x)) ≤ C.card
  | C, .ask i l r => SmallBias f B M (C.filter fun x => x i = false) l ∧
                        SmallBias f B M (C.filter fun x => x i = true) r

omit [Fintype I] [DecidableEq I] in
theorem branch_sum (C : Finset (Input I)) (i : I) (u v : Input I → ℤ) :
    (∑ x ∈ C, if x i then v x else u x) =
    (∑ x ∈ C.filter (fun x => x i = false), u x) +
    ∑ x ∈ C.filter (fun x => x i = true), v x := by
  rw [sum_filter,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by cases a : x i <;> simp

omit [DecidableEq I] in
theorem SmallBias.paid (s : SmallBias f B M C T) (pos : 0 ≤ M) :
    M*(∑ x ∈ C, score (T.run x) (f x)) ≤
    ∑ x ∈ C, (1 + if x ∈ B then M else 0) := by
  induction T generalizing C with
  | leaf b =>
    have mono : ∑ x ∈ C, (1:ℤ) ≤ ∑ x ∈ C, (1 + if x ∈ B then M else 0) :=
      sum_le_sum fun _ _ => by split_ifs <;> omega
    rcases s with all|cheap
    · rw [mul_sum]
      apply sum_le_sum
      intro x hx
      rw [if_pos (all hx)]
      unfold score
      split_ifs <;> linarith
    exact (cheap b).trans (by simpa using mono)
  | ask i l r hl hr =>
    obtain ⟨a,b⟩ := s
    let charge (x : Input I) := 1 + if x ∈ B then M else 0
    have eq (x : Input I) : score ((UniformBarrier.Tree.ask i l r).run x) (f x) =
        if x i then score (r.run x) (f x) else score (l.run x) (f x) := by
      cases m : x i <;> simp [UniformBarrier.Tree.run,m]
    simp_rw [eq]
    rw [branch_sum,mul_add]
    have cost := branch_sum C i charge charge
    simp only [ite_self] at cost
    exact (add_le_add (hl a) (hr b)).trans cost.ge

theorem gain_bound (s : SmallBias f B M univ T) (pos : 0 ≤ M) :
    M*gain T f ≤ (Fintype.card (Input I) : ℤ) + B.card*M := by
  have h := s.paid pos
  rw [sum_add_distrib,← sum_filter] at h
  simpa [gain] using h

/-- If all exceptional inputs lie in a small set or reach a deep
leaf, recover a leaf bound with the error and advantage terms exposed. -/
theorem price (s : SmallBias f B M univ T) (pos : 0 ≤ M)
    (bad : Finset (Input I)) (counted : ∀ x ∈ B, x ∈ bad ∨ L ≤ (T.tested x).card) :
    (M * gain T f - Fintype.card (Input I) - bad.card*M) * 2^L ≤
      (T.leaves : ℤ) * Fintype.card (Input I) * M := by
  have sub : B ⊆ bad ∪ deep T L := fun x hx => by simpa [deep] using counted x hx
  have k : (B.card : ℤ) ≤ bad.card + (deep T L).card := by
    exact_mod_cast ((card_le_card sub).trans (card_union_le _ _))
  have d : ((deep T L).card : ℤ) * 2^L ≤ (T.leaves : ℤ) * Fintype.card (Input I) := by
    exact_mod_cast deep_le T L
  have z : M * gain T f - Fintype.card (Input I) - bad.card*M ≤ ((deep T L).card : ℤ)*M := by
    linarith only [gain_bound s pos,mul_le_mul_of_nonneg_right k pos]
  refine (mul_le_mul_of_nonneg_right z (show (0:ℤ) ≤ 2^L by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right d pos]

end Direct.Band
