import Direct.PolyLiftAverage
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Polynomial selectors for a family of blocks of bounded load. A bit that
appears in several selected blocks flips with probability `q` of the number
of occurrences. Only the empty and singleton selections must be deterministic. -/

open Finset Direct.PolyFlip
namespace Direct.PolySign

variable {I J : Type} {d m L : ℕ}

/-- Compose a univariate polynomial with a function on the Boolean cube. -/
theorem degree_eval {f : (J → Bool) → ℝ} (hf : DegreeLE d f)
    (q : Polynomial ℝ) (hd : q.natDegree ≤ m) :
    DegreeLE (m * d) (fun z => q.eval (f z)) := by
  simp only [Polynomial.eval_eq_sum_range]
  refine degree_sum (range (q.natDegree + 1)) (fun k z => q.coeff k * f z ^ k) ?_
  intro k hk
  have h : k ≤ m := (Nat.le_of_lt_succ (mem_range.mp hk)).trans hd
  exact degree_mono (degree_const_mul (q.coeff k) (degree_pow k hf))
    (Nat.mul_le_mul_right d h)

private noncomputable def selected (s : Finset J) (z : J → Bool) : ℝ :=
  ∑ j ∈ s, if z j then (1 : ℝ) else 0

private theorem degree_selected (s : Finset J) : DegreeLE 1 (selected s) := by
  refine degree_sum s (fun j z => if z j then (1 : ℝ) else 0) ?_
  intro j _
  refine degree_depends {j} (card_singleton j).le ?_
  intro x y h
  simp only [h j (mem_singleton_self _)]

private theorem selected_range {s : Finset J} (hs : s.card ≤ L) (z : J → Bool) :
    0 ≤ selected s z ∧ selected s z ≤ L := by
  unfold selected
  rw [sum_boole]
  exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ((card_filter_le _ _).trans hs)⟩

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A bounded selector polynomial on counts yields a bounded lift of the original
function with exactly the prescribed value at zero and each singleton. -/
theorem selector_lift {p : (I → Bool) → ℝ} (hp : DegreeLE d p)
    (x : I → Bool) (G : J → Finset I)
    (hc : ∀ i, (univ.filter (fun j => i ∈ G j)).card ≤ L)
    {A : ℝ} (hb : ∀ x, |p x| ≤ A) (q : Polynomial ℝ) (hd : q.natDegree ≤ m)
    (ho : q.eval 0 = 0) (ht : q.eval 1 = 1)
    (hr : ∀ t : ℝ, 0 ≤ t → t ≤ L → 0 ≤ q.eval t ∧ q.eval t ≤ 1) :
    ∃ h : (J → Bool) → ℝ, DegreeLE (m * d) h ∧ (∀ z, |h z| ≤ A) ∧
      h (fun _ => false) = p x ∧
      ∀ j, h (fun k => decide (k = j)) = p (fun i => if i ∈ G j then !(x i) else x i) := by
  let s (i : I) := univ.filter (fun j => i ∈ G j)
  let w (i : I) (z : J → Bool) := q.eval (selected (s i) z)
  have deg (i : I) : DegreeLE m (w i) := by
    simpa only [Nat.mul_one] using degree_eval (degree_selected (s i)) q hd
  have rng (i : I) (z : J → Bool) : 0 ≤ w i z ∧ w i z ≤ 1 := by
    obtain ⟨lo, hi⟩ := selected_range (hc i) z
    exact hr _ lo hi
  obtain ⟨h, dh, bh, at_mask⟩ := average_lift hp x hb w deg rng
  refine ⟨h, dh, bh, ?_, ?_⟩
  · have zero (i : I) : w i (fun _ => false) = if i ∈ (∅ : Finset I) then 1 else 0 := by
      simp [w, selected, ho]
    simpa using at_mask (fun _ => false) ∅ zero
  · intro j
    apply at_mask _ (G j)
    intro i
    simp only [w, selected, decide_eq_true_eq, sum_ite_eq']
    by_cases hi : i ∈ G j <;> simp [s, hi, ht, ho]

end Direct.PolySign
