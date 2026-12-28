import Direct.CutGlue

/-! A hidden schedule supplies a feasible prefix at every accuracy level. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

variable {I : Type} [DecidableEq I]

abbrev Measure (I : Type) := Set (Word I) → I → ℕ

def separates (w : Measure I) (C : Set (Word I)) (S P : Finset I) (g : ℕ) :=
  ∀ i ∈ P, ∀ j ∈ S, j ∉ P → w C j + g ≤ w C i

def closeTable (w a : Measure I) (e : ℕ) (C : Set (Word I)) (S : Finset I) :=
  ∀ i ∈ S, w C i ≤ a C i + e ∧ a C i ≤ w C i + e

variable {C : Set (Word I)} {S P R : Finset I} {w a : Measure I} {g e : ℕ}

omit [DecidableEq I] in
theorem order_preserved (h : separates w C S P g) (s : P ⊆ S)
    (near : closeTable w a e C S) (gap : 2*e < g) : separates a C S P 1 := by
  intro i m j n out
  have l := (near i (s m)).1
  have r := (near j n).2
  have k := h i m j n out
  omega

omit [DecidableEq I] in
theorem nested (l : separates a C S P 1) (k : separates a C S R 1)
    (p : P ⊆ S) (r : R ⊆ S) : P ⊆ R ∨ R ⊆ P := by
  by_contra! bad
  obtain ⟨i,m,out⟩ := not_subset.mp bad.1
  obtain ⟨j,n,off⟩ := not_subset.mp bad.2
  have u := l i m j (r n) off
  have v := k j n i (p m) out
  omega

omit [DecidableEq I] in
theorem unique_prefix (l : separates a C S P 1) (k : separates a C S R 1)
    (p : P ⊆ S) (r : R ⊆ S) (same : P.card = R.card) : P = R := by
  rcases nested l k p r with h|h
  · exact eq_of_subset_of_card_le h same.ge
  · exact (eq_of_subset_of_card_le h same.le).symm

/-- Terminal eligibility is local, allowing completely different terminal
functions for the different assignments at a group. -/
abbrev Terminal (I : Type) := Finset I → Set (Word I) → Prop

inductive Groups (endTest : Terminal I) (meas : Measure I) (gap : ℕ) :
    ℕ → Finset I → Set (Word I) → Prop
  | finish {b S C} (leaf : endTest S C) : Groups endTest meas gap b S C
  | join {b S C P} (small : P ⊆ S) (pos : 0 < P.card)
      (order : separates meas C S P gap)
      (cells : ∀ x, Groups endTest meas gap b (S \ P) (fixOn C P x)) :
      Groups endTest meas gap (b + P.card) S C

variable {E A : Terminal I} {b : ℕ}

theorem recover_prefixes (h : Groups E w g b S C) (gap : 2*e < g)
    (measured : ∀ C S, closeTable w a e C S)
    (admitEnd : ∀ S C, E S C → A S C) : Groups A a 1 b S C := by
  induction h with
  | finish endNow => exact .finish (admitEnd _ _ endNow)
  | join sub pos order _ ih =>
    exact .join sub pos (order_preserved order sub (measured _ _) gap) ih

variable [Fintype I] {f : Word I → Bool} {q r d : ℕ}

theorem grouped_solution (h : Groups A a 1 b S C)
    (ok : ∀ U F, A U F → possible f q r d U F) :
    possible f q (r+b) (d+b) S C := by
  induction h with
  | @finish b S C leaf =>
    obtain ⟨t,fr,s,rank,depth,err⟩ := ok _ _ leaf
    exact ⟨t,fr,s,by omega,by omega,err⟩
  | @join b S C P sub _ _ _ ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact glue_group sub ih

theorem count_sum (b : ℕ) :
    (∑ j ∈ range b, 2^(j+1) * 4^(b-(j+1))) + 2^b = 4^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ']
    have h : (∑ j ∈ range b, 2^(j+1+1) * 4^(b+1-(j+1+1))) =
        2 * (∑ j ∈ range b, 2^(j+1) * 4^(b-(j+1))) := by
      rw [mul_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [Nat.succ_sub_succ_eq_sub,pow_succ (2:ℕ) (i+1)]
      ring
    rw [h]
    simp only [zero_add,Nat.add_sub_cancel,pow_one]
    rw [pow_succ 2 b,pow_succ 4 b]
    omega

theorem group_visits (b : ℕ) :
    1 + (∑ j ∈ range b, 2^(j+1) * 4^(b-(j+1))) ≤ 4^b := by
  have := count_sum b
  have one : 1 ≤ (2:ℕ)^b := Nat.one_le_pow _ _ (by decide)
  omega

end Direct.Cut
