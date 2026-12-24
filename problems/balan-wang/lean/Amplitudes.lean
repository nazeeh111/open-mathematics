import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The exact squared lower Lipschitz inequality for real amplitudes modulo sign.
No spanning assumption is required. The statement compares the whole sets of
admissible constants and directly implies equality of the two sharp values.
-/
namespace CriticalFrames
open Finset

variable {m n : ℕ}
abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev Rows (n m : ℕ) := Fin n → Vec m →ₗ[ℝ] ℝ

/-- Homogeneous equations together with prescribed zeros, by elementary elimination. -/
theorem nullspace (A : Rows n m) (S : Finset (Fin n)) (Z : Finset (Fin m))
    (h : S.card + Z.card < m) :
    ∃ x : Vec m, x ≠ 0 ∧ (∀ i ∈ S, A i x = 0) ∧ (∀ j ∈ Z, x j = 0) := by
  classical
  induction S using Finset.induction_on generalizing Z with
  | empty =>
    have hcard : Z.card < (univ : Finset (Fin m)).card := by simpa using h
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_not_mem_of_card_lt_card hcard
    refine ⟨fun k => if k = j then 1 else 0, ?_, by simp, ?_⟩
    · intro hzero
      have := congrFun hzero j
      simp at this
    · intro k hk
      exact if_neg (fun hkj : k = j => hj (hkj ▸ hk))
  | @insert i T hi ih =>
    rw [card_insert_of_not_mem hi] at h
    obtain ⟨x,hx,ht,hz⟩ := ih Z (by omega)
    by_cases e : A i x = 0
    · refine ⟨x,hx,?_,hz⟩
      simpa only [forall_mem_insert] using And.intro e ht
    have hv : ∃ j, x j ≠ 0 := by
      apply Classical.byContradiction
      intro hn
      apply hx
      exact funext (fun j => Classical.byContradiction (fun hj => hn ⟨j,hj⟩))
    obtain ⟨j,hj⟩ := hv
    have hn : j ∉ Z := fun hjZ => hj (hz j hjZ)
    obtain ⟨y,hy,hT,hZ⟩ := ih (insert j Z) (by rw [card_insert_of_not_mem hn]; omega)
    let c := A i y / A i x
    refine ⟨y - c • x, ?_, ?_, ?_⟩
    · intro he
      have he' := congrFun he j
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hZ j (mem_insert_self _ _),
        Pi.zero_apply,zero_sub,neg_eq_zero] at he'
      have hc := (mul_eq_zero.mp he').resolve_right hj
      exact hy (by simpa only [hc,zero_smul,sub_zero] using he)
    · intro k hk
      rw [map_sub,map_smul,smul_eq_mul]
      rcases mem_insert.mp hk with hki | hk
      · rw [hki]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ e).symm
      · rw [hT k hk,ht k hk,mul_zero,sub_zero]
    · intro k hk
      simp only [Pi.sub_apply,Pi.smul_apply,hz k hk,hZ k (mem_insert_of_mem hk),
        smul_zero, sub_zero]

noncomputable def sqSize (x : Vec m) : ℝ := ∑ j, x j ^ 2

theorem size_nonneg (x : Vec m) : 0 ≤ sqSize x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem size_pos (x : Vec m) (hx : x ≠ 0) : 0 < sqSize x := by
  have hv : ∃ j, x j ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    exact hx (funext (fun j => Classical.byContradiction (fun hj => hn ⟨j,hj⟩)))
  obtain ⟨j,hj⟩ := hv
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero hj⟩

theorem size_smul (x : Vec m) (c : ℝ) : sqSize (c • x) = c^2 * sqSize x := by
  simp only [sqSize,mul_sum,Pi.smul_apply,smul_eq_mul,mul_pow]

theorem large_kernel (A : Rows n m) (S : Finset (Fin n)) (h : S.card < m)
    (u : Vec m) : ∃ v : Vec m, sqSize u ≤ sqSize v ∧ ∀ i ∈ S, A i v = 0 := by
  obtain ⟨x,hx,hS,_⟩ := nullspace A S ∅ (by simpa using h)
  let c := 1 + sqSize u / sqSize x
  have hpos := size_pos x hx
  have hc : 1 ≤ c := le_add_of_nonneg_right (div_nonneg (size_nonneg u) hpos.le)
  refine ⟨c • x, ?_, ?_⟩
  · rw [size_smul]
    calc
      _ ≤ c * sqSize x := by
        unfold c
        rw [add_mul,one_mul,div_mul_cancel₀ _ hpos.ne']
        exact le_add_of_nonneg_left hpos.le
      _ ≤ c^2 * sqSize x := by
        apply mul_le_mul_of_nonneg_right _ hpos.le
        nlinarith
  · intro i hi
    rw [map_smul,hS i hi,smul_zero]

theorem scalar_identity (a b : ℝ) :
    (|a| - |b|)^2 = min ((a-b)^2) ((a+b)^2) := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha,abs_of_nonneg hb,min_eq_left (by nlinarith)]
  · rw [abs_of_nonneg ha,abs_of_nonpos hb,min_eq_right (by nlinarith)]
    ring
  · rw [abs_of_nonpos ha,abs_of_nonneg hb,min_eq_right (by nlinarith)]
    ring
  · rw [abs_of_nonpos ha,abs_of_nonpos hb,min_eq_left (by nlinarith)]
    ring

/-- A lower bound for all m-row restrictions automatically holds on larger sets. -/
theorem larger_sets (A : Rows n m) (t : ℝ)
    (h : ∀ S : Finset (Fin n), S.card = m → ∀ u, t * sqSize u ≤ ∑ i ∈ S, (A i u)^2)
    (S : Finset (Fin n)) (hc : m ≤ S.card) (u : Vec m) :
    t * sqSize u ≤ ∑ i ∈ S, (A i u)^2 := by
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq hc
  exact (h T hT u).trans (sum_le_sum_of_subset_of_nonneg hTS (fun _ _ _ => sq_nonneg _))

/-- Critical count 2m-1. The square of a nonnegative amplitude lower constant
is admissible if and only if it bounds all squared least singular values. -/
theorem amplitude_iff (A : Rows n m) (count : n + 1 = 2*m) (t : ℝ) (ht : 0 ≤ t) :
    (∀ x y : Vec m, t * min (sqSize (x - y)) (sqSize (x + y)) ≤
      ∑ i, (|A i x| - |A i y|)^2) ↔
    (∀ S : Finset (Fin n), S.card = m → ∀ u, t * sqSize u ≤ ∑ i ∈ S, (A i u)^2) := by
  classical
  constructor
  · intro h S hs u
    have hc : Sᶜ.card < m := by rw [card_compl,Fintype.card_fin]; omega
    obtain ⟨v,hv,hz⟩ := large_kernel A Sᶜ hc u
    let x := v+u
    let y := v-u
    have hu : x-y = (2:ℝ) • u := by
      funext i
      simp only [x,y,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    have hw : x+y = (2:ℝ) • v := by
      funext i
      simp only [x,y,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    have hxy := h x y
    rw [hu,hw,size_smul,size_smul,min_eq_left (mul_le_mul_of_nonneg_left hv (sq_nonneg _))] at hxy
    let f (i : Fin n) := (|A i x| - |A i y|)^2
    have he (i : Fin n) : f i = min ((2*A i u)^2) ((2*A i v)^2) := by
      unfold f
      rw [scalar_identity,← map_sub,← map_add,hu,hw,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have z : ∑ i ∈ Sᶜ, f i = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [he,hz i hi,mul_zero,zero_pow (by decide : 2 ≠ 0),min_eq_right (sq_nonneg _)]
    have hs' : ∑ i ∈ S, f i ≤ 2^2 * ∑ i ∈ S, (A i u)^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [he, ← mul_pow]
      exact min_le_left _ _
    change _ ≤ ∑ i, f i at hxy
    rw [← sum_add_sum_compl S f,z,add_zero] at hxy
    linarith only [hxy,hs']
  · intro h x y
    let S := Finset.univ.filter (fun i => (A i (x-y))^2 ≤ (A i (x+y))^2)
    let f (i : Fin n) := (|A i x| - |A i y|)^2
    have he (i : Fin n) : f i = min ((A i (x-y))^2) ((A i (x+y))^2) := by
      unfold f
      rw [scalar_identity,map_sub,map_add]
    have upper (T : Finset (Fin n)) : ∑ i ∈ T, f i ≤ ∑ i, f i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => sq_nonneg _)
    by_cases hs : m ≤ S.card
    · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) ht).trans
        ((larger_sets A t h S hs (x-y)).trans ((le_of_eq ?_).trans (upper S)))
      apply sum_congr rfl
      intro i hi
      rw [he,min_eq_left (mem_filter.mp hi).2]
    · have hc : m ≤ Sᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) ht).trans
        ((larger_sets A t h Sᶜ hc (x+y)).trans ((le_of_eq ?_).trans (upper Sᶜ)))
      apply sum_congr rfl
      intro i hi
      have hn : ¬ (A i (x-y))^2 ≤ (A i (x+y))^2 :=
        fun hle => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,hle⟩)
      rw [he,min_eq_right (le_of_not_ge hn)]

end CriticalFrames
#print axioms CriticalFrames.amplitude_iff
