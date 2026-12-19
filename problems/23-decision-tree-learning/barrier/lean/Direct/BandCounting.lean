import Direct.BandCompile

/-! Uniform mass of paths with many distinct tests, including trees with repetitions. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Band
set_option maxHeartbeats 1900000

variable {I : Type} [DecidableEq I] [Fintype I] {L : ℕ}

def deep (T : UniformBarrier.Tree I) (L : ℕ) :=
  univ.filter fun x => L ≤ (T.tested x).card

theorem cylinders (T : UniformBarrier.Tree I) (C : Finset (Input I))
    (P : Finset I) (hc : Cell C P) (L : ℕ) :
    (C.filter fun x => L ≤ (P ∪ T.tested x).card).card * 2^L ≤
      T.leaves * Fintype.card (Input I) := by
  induction T generalizing C P with
  | leaf b =>
    by_cases h : L ≤ P.card
    · simp only [UniformBarrier.Tree.tested,union_empty,h,UniformBarrier.Tree.leaves,one_mul]
      rw [show (C.filter fun _ => True) = C by simp]
      obtain h0|⟨x,hx⟩ := C.eq_empty_or_nonempty
      · simp [h0]
      exact (Nat.mul_le_mul_left C.card (Nat.pow_le_pow_right (by decide) h)).trans
        (pinned_bound C P x (fun y hy => (hc x hx y).mp hy))
    simp [UniformBarrier.Tree.tested,h]
  | ask i l r hl hr =>
    let A := C.filter fun x => L ≤ (P ∪ (UniformBarrier.Tree.ask i l r).tested x).card
    have split := filter_card_add_filter_neg_card_eq_card (s := A) (fun x => x i = false)
    have e : (A.filter fun x => x i = false) =
        ((C.filter fun x => x i = false).filter fun x =>
          L ≤ (insert i P ∪ l.tested x).card) := by
      ext x
      cases h : x i <;> simp [A,UniformBarrier.Tree.tested,h,and_right_comm,insert_union]
    have o : (A.filter fun x => ¬ x i = false) =
        ((C.filter fun x => x i = true).filter fun x =>
          L ≤ (insert i P ∪ r.tested x).card) := by
      ext x
      cases h : x i <;> simp [A,UniformBarrier.Tree.tested,h,and_right_comm,insert_union]
    rw [e,o] at split
    change A.card * 2^L ≤ _
    rw [← split,add_mul,UniformBarrier.Tree.leaves,add_mul]
    exact Nat.add_le_add (hl _ _ (hc.branch i false)) (hr _ _ (hc.branch i true))

theorem deep_le (T : UniformBarrier.Tree I) (L : ℕ) :
    (deep T L).card * 2^L ≤ T.leaves * Fintype.card (Input I) := by
  have h : Cell univ (∅ : Finset I) := by simp [Cell,Agrees]
  simpa only [empty_union,deep] using cylinders T univ _ h L


end Direct.Band
