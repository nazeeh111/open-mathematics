import StairGeometry

/-! Counts and placement for every step size e≤q. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs.Blueprint
open AxisChange Fifteen Finset

variable {d g q e : ℕ}

private theorem horizontal_count (p : Parameters d g q e) (fit : e≤q) :
    (∑ z, (boxes d g q e z).count false)=horizontal d g q e := by
  have zero (i : Fin (d+1)) : i.val=0 ↔ i=0 :=
    ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  have first : (∑ i : Fin (d+1), (row d g q e i.val).count false)=
      (d+1)*e+(d-1)*(q-e) := by
    simp only [row,Block.count,if_true,mul_one,zero]
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_ite_eq',
      if_pos (mem_univ _)]
  have total : (d+1)*e+(d-1)*(q-e)+fixedCols d g q e*(d+2)=horizontal d g q e := by
    unfold horizontal
    linarith only [congrArg (fun z => (d-1)*z) (Nat.sub_add_cancel fit),
      congrArg (fun z => z*e) p.toScale.step]
  simp only [boxes,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,first]
  simpa [left,right,final,Block.count] using total

private theorem vertical_count (g : ℕ) (fit : e≤q) :
    (∑ z, (boxes d g q e z).count true)=vertical d q e := by
  have single (i : Fin d) :
      (left d g q e i.val).count true+(right d g q e i.val).count true=peak d q e := by
    simp only [left,right,Block.count,if_true,mul_one,peak]
    linarith only [congrArg (fun z => e*z) (Nat.sub_add_cancel i.isLt.le),
      congrArg (fun z => d*z) (Nat.sub_add_cancel fit)]
  have total : (∑ i : Fin d, (left d g q e i.val).count true)+
      (∑ i : Fin d, (right d g q e i.val).count true)=vertical d q e := by
    rw [← sum_add_distrib,sum_congr rfl (fun i _ => single i),sum_const,smul_eq_mul,
      card_univ,Fintype.card_fin,vertical]
  simp only [boxes,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  simpa [row,final,Block.count] using total

theorem layout (p : Parameters d g q e) (fit : e≤q) :
    ∃ G : Fin (3*d+2) → Block,
      Layout (width d g) (board d g) (short d g) (long d g)
        (horizontal d g q e) (vertical d q e) G := by
  have card : Fintype.card (Index d)=3*d+2 := by simp [Index]; omega
  let f := (Fintype.equivFinOfCardEq card).symm
  refine ⟨boxes d g q e ∘ f,?_,?_,fun i => inside p fit (f i),
    fun i j ne => separate p (f i) (f j) (fun h => ne (f.injective h))⟩
  · exact (f.sum_comp (fun i => (boxes d g q e i).count false)).trans (horizontal_count p fit)
  · exact (f.sum_comp (fun i => (boxes d g q e i).count true)).trans (vertical_count g fit)

#print axioms layout
end PalletLoading.Support.Sampling.Profile.Stairs.Blueprint
