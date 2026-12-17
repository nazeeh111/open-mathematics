import Direct.PrimeSupport
import Direct.PrimeWeights
import Mathlib.Tactic.FieldSimp

/-! Express the induction hypothesis simultaneously for all degree
bounds and all indexed finite families of distinct prime certificates.
The dimension parameter counts supporting coordinates. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes

set_option maxHeartbeats 1600000

variable {I J : Type} [DecidableEq I] {D B T S : Finset I}
  {P : J → Finset I} {x : J → Input I} {A : Finset J} {f : Fn I}
  {n a d : ℕ} {q : ℝ}

def weightP (q : ℝ) (S : Finset I) := (1/q)^S.card
def total (q : ℝ) (A : Finset J) (P : J → Finset I) :=
  ∑ j ∈ A, weightP q (P j)

def Valid (A : Finset J) (P : J → Finset I) (x : J → Input I) (f : Fn I) :=
  Distinct A P x ∧ ∀ j ∈ A, Prime f (P j) (x j)

def Upper (q : ℝ) (f : Fn I) :=
  ∀ {J : Type} {A : Finset J} {P : J → Finset I} {x : J → Input I},
    Valid A P x f → total q A P ≤ 1

def Fits (a : ℕ) (q : ℝ) := (a:ℝ)+2 ≤ q ∨ (a ≤ 1 ∧ 2 ≤ q)

def Earlier (I : Type) [DecidableEq I] (n : ℕ) :=
  ∀ {T : Finset I} {f : Fn I} {a : ℕ} {q : ℝ},
    T.card < n → Uses T f → Low a f → Fits a q → Upper q f

omit [DecidableEq I] in
theorem Valid.sub (h : Valid A P x f) {E : Finset J} (sub : E ⊆ A) :
    Valid E P x f := ⟨h.1.restrict sub,fun j hj => h.2 j (sub hj)⟩

theorem Fits.two (w : Fits a q) : 2 ≤ q := by
  rcases w with h|h
  · linarith only [h,Nat.cast_nonneg (α := ℝ) a]
  exact h.2

theorem Fits.pos (w : Fits a q) : 0 < q := lt_of_lt_of_le (by norm_num) w.two

theorem Fits.above (w : Fits a q) (h : d ≤ a) (big : 2 ≤ d) : (d:ℝ)+2 ≤ q := by
  rcases w with left|right
  · linarith only [left,(show (d:ℝ) ≤ a by exact_mod_cast h)]
  omega

omit [DecidableEq I] in
theorem weightP_nonneg (pos : 0 < q) (T : Finset I) : 0 ≤ weightP q T :=
  pow_nonneg (one_div_nonneg.mpr pos.le) _

omit [DecidableEq I] in
theorem total_nonneg (pos : 0 < q) (A : Finset J) (P : J → Finset I) :
    0 ≤ total q A P := sum_nonneg fun _ _ => weightP_nonneg pos _

theorem earlier_pins (ih : Earlier I D.card) (data : Uses D f) (low : Low a f)
    (ok : Fits a q) (valid : Valid A P x f)
    {y : Input I} (inc : Includes A P x T y) (ne : T.Nonempty) :
    total q A P ≤ weightP q T := by
  by_cases empty : A.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp empty]
    simpa [total] using weightP_nonneg ok.pos T
  obtain ⟨u,hu⟩ := empty
  have sub : T ⊆ D := (inc u hu).1.trans ((valid.2 u hu).support data)
  let R := fun j => P j \ T
  have v : Valid A R x (pin T y f) :=
    ⟨valid.1.without inc,fun j hj => down_many (valid.2 j hj) (inc j hj).1 (inc j hj).2⟩
  have e := ih (shrink_card sub ne) (data.fix T y) (pin_low low T y) ok v
  calc
    total q A P = total q A R * weightP q T := by
      unfold total
      rw [sum_mul]
      apply sum_congr rfl
      intro j hj
      simp only [R,weightP,← pow_add,size_left (inc j hj).1]
    _ ≤ _ := (mul_le_mul_of_nonneg_right e (weightP_nonneg ok.pos T)).trans_eq (one_mul _)

theorem single_cost (ih : Earlier I D.card) (data : Uses D f) (low : Low a f)
    (ok : Fits a q) (valid : Valid A P x f) {i : I} {b : Bool}
    (hit : ∀ j ∈ A, i ∈ P j ∧ x j i = b) : total q A P ≤ 1/q := by
  have inc : Includes A P x {i} (fun _ => b) := by
    intro j hj
    refine ⟨singleton_subset_iff.mpr (hit j hj).1,?_⟩
    intro l hl
    rw [mem_singleton.mp hl]
    exact (hit j hj).2
  simpa only [weightP,card_singleton,pow_one] using
    earlier_pins ih data low ok valid inc (singleton_nonempty _)

omit [DecidableEq I] in
theorem flat_mass (flat : Flat f) (q : ℝ) : Upper q f := by
  intro J A P x v
  have bound := one v.1 v.2 flat
  have each : ∀ j ∈ A, weightP q (P j) = 1 := fun j hj => by
    simp [weightP,(v.2 j hj).empty flat]
  refine (sum_congr rfl each).le.trans ?_
  simpa using (show (A.card:ℝ) ≤ 1 by exact_mod_cast bound)

def portion (A : Finset J) (g : J → Prop) := A.filter g

theorem in_portion {j : J} {g : J → Prop} : j ∈ portion A g ↔ j ∈ A ∧ g j := mem_filter

theorem portion_sub (A : Finset J) (g : J → Prop) : portion A g ⊆ A := filter_subset _ _

omit [DecidableEq I] in
theorem union_total {K : Type} (pos : 0 < q) (E : Finset K)
    (g : K → J → Prop) (hit : ∀ j ∈ A, ∃ k ∈ E, g k j) :
    total q A P ≤ ∑ k ∈ E, total q (portion A (g k)) P := by
  simp only [total,portion,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  obtain ⟨k,hk,yes⟩ := hit j hj
  have h := single_le_sum (s := E) (f := fun t => if g t j then weightP q (P j) else 0)
    (fun a _ => by dsimp only; split; exact weightP_nonneg pos _; exact le_rfl) hk
  simpa only [if_pos yes] using h

theorem branch_small (ih : Earlier I D.card) (data : Uses D f) (low : Low a f)
    (ok : Fits a q) (high : Highest f B) (fit : 2*(B.card:ℝ) ≤ q) : Upper q f := by
  intro J A P x v
  let hits := fun (z : I × Bool) (j : J) => z.1 ∈ P j ∧ x j z.1 = z.2
  let C := B ×ˢ (univ : Finset Bool)
  have h : ∀ j ∈ A, ∃ z ∈ C, hits z j := by
    intro j hj
    obtain ⟨i,h⟩ := high.hits (v.2 _ hj).1
    obtain ⟨ib,ip⟩ := mem_inter.mp h
    exact ⟨(i,x j i),mem_product.mpr ⟨ib,mem_univ _⟩,ip,rfl⟩
  refine (union_total (P := P) ok.pos C hits h).trans ?_
  calc
    _ ≤ ∑ _ ∈ C, 1/q := by
      apply sum_le_sum
      intro z _
      exact single_cost ih data low ok (v.sub (portion_sub A (hits z)))
        (b := z.2) (i := z.1) (fun _ hj => (in_portion.mp hj).2)
    _ ≤ 1 := by
      simp only [C,card_product,card_univ,Fintype.card_bool,sum_const,nsmul_eq_mul,
        Nat.cast_mul,Nat.cast_ofNat,← mul_div_assoc,mul_one]
      rw [div_le_iff₀ ok.pos]
      linarith only [fit]

end Direct.Primes
