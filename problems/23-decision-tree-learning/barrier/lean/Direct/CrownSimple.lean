import Direct.CrownBox

/-! Complementary subcubes specify a literal. A single cherry forces a constant cofactor. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f : Fb I}

def literal (f : Fb I) : Prop := ∃ i c, ∀ x, f x = false ↔ x i = c

omit [Fintype I] in
theorem literal_of_boxes (a : box f false) (b : box f true) : literal f := by
  obtain ⟨R,r,l⟩ := a
  obtain ⟨S,s,h⟩ := b
  have clash : ∃ i ∈ R, i ∈ S ∧ r i ≠ s i := by
    by_contra no
    push_neg at no
    have e : f (splice R r s) = false := (l _).mpr (by intro i hi; simp [splice,hi])
    have z : f (splice R r s) = true := by
      apply (h _).mpr
      intro i hi
      by_cases p : i ∈ R
      · exact (by simp [splice,p,no i p hi])
      simp [splice,p]
    exact Bool.false_ne_true (e.symm.trans z)
  obtain ⟨i,ir,is,ne⟩ := clash
  refine ⟨i,r i,fun x => ⟨fun P => (l _).mp P i ir,?_⟩⟩
  intro eq
  cases t : f x
  · rfl
  exact (ne (eq.symm.trans ((h _).mp t i is))).elim

theorem literal_of_units (a : live f) (p : U false f = 1) (q : U true f = 1) :
    literal f :=
  literal_of_boxes ((U_iff_box (live_values a false)).mp p)
    ((U_iff_box (live_values a true)).mp q)

theorem chain_head (p : V f = 1) :
    ∃ i a, ¬ live (atBit f i a) ∧ V (atBit f i (!a)) ≤ 1 := by
  suffices ∀ {g : Fb I} {m : ℕ}, Ch g m → m = 1 →
      ∃ i a, ¬live (atBit g i a) ∧ V (atBit g i (!a)) ≤ 1 from this (V_realized f) p
  intro g m t e
  cases t with
  | leaf => contradiction
  | @ask g i l r a b =>
    have L := V_lower a
    have R := V_lower b
    by_cases ld : live (atBit g i false)
    · refine ⟨i,true,?_,by change V (atBit g i false) ≤ 1; omega⟩
      intro rd
      have := V_positive ld
      have := V_positive rd
      omega
    exact ⟨i,false,ld,by change V (atBit g i true) ≤ 1; omega⟩

end Direct.Crown
