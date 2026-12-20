import Sharp.Hyperplanes
import Sharp.Short
import Sharp.Price

/-! # Prime-field estimates, including the cases of equality -/
namespace AJT.Weights.Path.Sharp
open Finset AJT.Cosets
variable {p : ℕ} [Fact p.Prime]
  {X I : Type} [AddCommGroup X] [Module (ZMod p) X] [Fintype X] [Fintype I]

lemma priced (L : I → X →ₗ[ZMod p] ZMod p) (bad : I → ZMod p)
    (sep : ∀ x, (∀ i, L i x = 0) → x = 0)
    (cover : ∀ y, ∃ i, L i y = bad i)
    (priv : ∀ j, ∃ y, L j y = bad j ∧ ∀ i, i ≠ j → L i y ≠ bad i) :
    Fintype.card X ≤ price (Fintype.card I) := by
  classical
  obtain ⟨S,hs,du⟩ := select L sep
  have eq := select_size L S hs du
  rw [Fintype.card_coe] at eq
  by_cases two : p=2
  · have ne : S ≠ univ := by
      intro e
      subst S
      choose y hy using fun i => du i (mem_univ i)
      obtain ⟨i,h⟩ := cover (∑ j, (bad j + 1) • y j)
      simp only [map_sum,map_smul,smul_eq_mul,fun j => hy j i (mem_univ i),
        mul_ite,mul_zero,mul_one,Fintype.sum_ite_eq] at h
      exact one_ne_zero (add_left_cancel (h.trans (add_zero _).symm))
    have a := card_le_univ S
    have b : S.card ≠ Fintype.card I := fun h => ne (eq_univ_of_card S h)
    rw [eq,two]
    exact (Nat.pow_le_pow_right (by decide) (show S.card ≤ Fintype.card I-1 by omega)).trans
      (binary_price _)
  have ge := (Fact.out : p.Prime).two_le
  have big : 3 ≤ p := by omega
  have bound := hyperplanes big L bad sep cover priv
  by_cases small : Fintype.card I ≤ 3
  · have t : 3^(Fintype.card I-2) ≤ 2^(Fintype.card I-1) := by
      have h : ∀ i : Fin 4, 3^(i.val-2) ≤ 2^(i.val-1) := by decide
      exact h ⟨Fintype.card I, Nat.lt_succ_of_le small⟩
    exact bound.trans (t.trans (binary_price _))
  by_cases four : Fintype.card I=4
  · rw [four] at bound ⊢
    exact bound
  have size : 5 ≤ Fintype.card I := by omega
  have ne : Fintype.card X ≠ 3^(Fintype.card I-2) := by
    intro e
    have equal : p^S.card = 3^(Fintype.card I-2) := eq.symm.trans e
    have pos : 0 < S.card := by
      by_contra! h
      rw [le_antisymm h (Nat.zero_le _),pow_zero] at equal
      have t := Nat.pow_le_pow_right (by decide : 0<3)
        (show 1 ≤ Fintype.card I-2 by omega)
      rw [← equal,pow_one] at t
      omega
    have dv : p ∣ 3^(Fintype.card I-2) := equal ▸ dvd_pow_self p pos.ne'
    have pr := (Fact.out : Nat.Prime p)
    have ep := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow dv)
    rw [ep] at equal
    have c : S.card=Fintype.card I-2 := by
      rcases lt_trichotomy S.card (Fintype.card I-2) with x|x|x
      · exact (ne_of_lt (Nat.pow_lt_pow_right (by decide : 1<3) x) equal).elim
      · exact x
      exact (ne_of_lt (Nat.pow_lt_pow_right (by decide : 1<3) x) equal.symm).elim
    have t : (2 : ZMod p) ≠ 0 := by
      have d : ((2 : ℕ) : ZMod p) ≠ 0 := by
        intro z
        have v := congrArg ZMod.val z
        rw [ZMod.val_natCast_of_lt (by omega : 2 < p),ZMod.val_zero] at v
        omega
      simpa using d
    exact excess_two L bad cover priv S hs du t size c
  apply le_trans _ (price_large (show 4 ≤ Fintype.card I by omega)).1
  omega

#print axioms priced
end AJT.Weights.Path.Sharp
