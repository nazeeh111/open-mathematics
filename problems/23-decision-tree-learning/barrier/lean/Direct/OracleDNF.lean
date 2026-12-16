import Direct.OracleCorrect

/-! Unambiguous DNF implies both premises. The formula appears only
in the proof of the learner's guarantee. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Oracle

variable {I J : Type} [DecidableEq I] {w : ℕ}
def truth (P : J → Finset I) (v : J → Input I) (j : J) (x : Input I) : Prop :=
  Agrees (P j) x (v j)

def Formula (w : ℕ) (f : Fn I) (P : J → Finset I) (v : J → Input I) : Prop :=
  (∀ j, (P j).card ≤ w) ∧
  (∀ x i j, truth P v i x → truth P v j x → i = j) ∧
  (∀ x, f x = true ↔ ∃ i, truth P v i x)

variable {P : J → Finset I} {v : J → Input I} {f : Fn I}

theorem disjoint_xor (form : Formula w f P v) (C : Finset J) :
    Low w (fun x => decide (∃ i ∈ C, truth P v i x)) := by
  induction C using Finset.induction_on with
  | empty =>
    simpa using (constant (I := I) w false)
  | @insert j C hj ih =>
    let H := fun x => decide (truth P v j x)
    have bound : Low w H := by
      apply support (form.1 j)
      intro x y eq
      have e : truth P v j x ↔ truth P v j y := by
        exact ⟨fun hx k h => (eq k h).symm.trans (hx k h),
          fun hy k h => (eq k h).trans (hy k h)⟩
      simp [H,e]
    have eq : (fun x => decide (∃ i ∈ insert j C, truth P v i x)) =
        fun x => H x ^^ decide (∃ i ∈ C, truth P v i x) := by
      funext x
      by_cases h : truth P v j x
      · have e : ¬ ∃ i ∈ C, truth P v i x := by
          rintro ⟨i,hi,ok⟩
          exact hj ((form.2.1 x i j ok h) ▸ hi)
        simp [Finset.exists_mem_insert,H,h,e]
      simp [Finset.exists_mem_insert,H,h]
    rw [eq]
    exact low_xor bound ih

variable [Fintype I] [Fintype J]

theorem formula_bounds (form : Formula w f P v) : Low w f ∧ Bounded w true f := by
  constructor
  · have e : (fun x => decide (∃ i ∈ univ, truth P v i x)) = f := by
      funext x
      simp [← form.2.2]
    rw [← e]
    convert disjoint_xor form univ using 1
    funext x
    simp
  · intro x hx k pack
    obtain ⟨j,hj⟩ := (form.2.2 x).mp hx
    have cert : ∀ y, Agrees (P j) y x → f y = f x := by
      intro y eq
      rw [hx]
      exact (form.2.2 y).mpr ⟨j,fun i hi => (eq i hi).trans (hj i hi)⟩
    exact (pack_le pack cert).trans ((card_le_card inter_subset_left).trans (form.1 j))

theorem learn_disjoint (form : Formula w f P v) :
    (∀ z : Tape I w, height (learn z f w) ≤ w*w ∧ (learn z f w).leaves ≤ 2^(w*w)) ∧
    3 * Fintype.card (Tape I w) ≤
      4 * (univ.filter fun z : Tape I w => ∀ x, (learn z f w).run x = f x).card :=
  exact_oracle (formula_bounds form).1 (formula_bounds form).2

end Direct.Oracle
