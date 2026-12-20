import Prophet58.CoinSector
import Prophet58.CoinProduct
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Domain

/-! Factorization of a normalized counting polynomial once all
nonconstant complex polynomials under consideration have roots. -/
namespace Prophet58.Coin
noncomputable section
open Polynomial Finset

def split (P : ℝ[X]) :=
  ∃ (n : ℕ) (p : ℕ → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ P = coins (range n) p

def excludes (P : ℝ[X]) :=
  ∀ z : ℂ, Off z → P.eval₂ Complex.ofRealHom z ≠ 0

theorem split_one : split 1 := by
  refine ⟨0,fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩,?_⟩
  simp [coins]

theorem split_insert {P : ℝ[X]} (h : split P) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    split (ber a*P) := by
  obtain ⟨n,p,hp,rfl⟩ := h
  let q := fun i => if i=n then a else p i
  refine ⟨n+1,q,fun i => ?_,?_⟩
  · unfold q
    split
    · exact ⟨ha,hb⟩
    · exact hp _
  have u : coins (range n) q = coins (range n) p := by
    apply prod_congr rfl
    intro i hi
    simp [q,ne_of_lt (mem_range.mp hi)]
  have v : q n=a := by simp [q]
  unfold coins at u ⊢
  rw [prod_range_succ,v,u,mul_comm]

theorem normalized_factor {P : ℝ[X]} (h : mass P = 1)
    {r : ℝ} (hr : r ≤ 0) (e : P.eval r = 0) :
    ∃ (p : ℝ) (Q : ℝ[X]), 0 ≤ p ∧ p ≤ 1 ∧
      P = ber p*Q ∧ mass Q = 1 ∧ Q.natDegree < P.natDegree := by
  obtain ⟨B,f⟩ := (dvd_iff_isRoot.mpr (show IsRoot P r from e))
  have d : 0 < 1-r := by linarith only [hr]
  have c : 1/(1-r) ≤ 1 := (div_le_iff₀ d).mpr (by linarith only [hr])
  have b : B ≠ 0 := by
    intro z
    rw [mass_eq,f,z,mul_zero,eval_zero] at h
    exact zero_ne_one h
  have u : ber (1/(1-r))*C (1-r) = X-C r := by
    have v : (1-1/(1-r))*(1-r) = -r := by field_simp
    rw [ber,add_mul,mul_right_comm (C _) X,← map_mul,← map_mul,v,map_neg,
      div_mul_cancel₀ _ d.ne',map_one,one_mul]
    ring
  refine ⟨1/(1-r),C (1-r)*B,by positivity,c,?_,?_,?_⟩
  · rw [← mul_assoc,u,f]
  · rw [mass_eq,f,eval_mul,eval_sub,eval_X,eval_C] at h
    rw [mass_eq,eval_mul,eval_C,h]
  · have a : X - C r ≠ 0 := (monic_X_sub_C r).ne_zero
    rw [natDegree_C_mul d.ne',f,natDegree_mul a b,natDegree_X_sub_C]
    omega

theorem recurse (fta : ∀ f : ℂ[X], 0 < f.degree → ∃ z : ℂ, IsRoot f z)
    {P : ℝ[X]} (h : mass P = 1) (neg : excludes P) : split P := by
  suffices t : ∀ n : ℕ, ∀ Q : ℝ[X], Q.natDegree = n → mass Q = 1 → excludes Q →
      split Q from t _ P rfl h neg
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q d a r
    rcases n with _|n
    · have e := eq_C_of_natDegree_eq_zero d
      rw [mass_eq,e,eval_C] at a
      rw [e,a,map_one]
      exact split_one
    have q : 0 < (Q.map Complex.ofRealHom).degree := by
      rw [degree_map_eq_of_injective Complex.ofRealHom.injective,
        ← natDegree_pos_iff_degree_pos,d]
      exact Nat.succ_pos _
    obtain ⟨z,hz⟩ := fta _ q
    rw [IsRoot,eval_map] at hz
    have k : ¬Off z := fun u => r z u hz
    unfold Off at k
    push_neg at k
    obtain ⟨t,ht,rfl⟩ := k
    have w : Q.eval t=0 := by
      apply Complex.ofRealHom.injective
      rw [map_zero,← eval₂_at_apply]
      exact hz
    obtain ⟨p,B,hp,hu,e,f,g⟩ := normalized_factor a ht w
    have s : excludes B := by
      intro z hz v
      apply r z hz
      rw [e,eval₂_mul,v,mul_zero]
    rw [d] at g
    rw [e]
    exact split_insert (ih _ g _ rfl f s) hp hu

end
end Prophet58.Coin
