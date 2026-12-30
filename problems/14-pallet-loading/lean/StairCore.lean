import StairGeometry
import StairStrips

/-! Take the moving grids on their own. This leaves room to fill the
right-hand rectangle with an arbitrary number of additional strips. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs.Blueprint
open AxisChange Fifteen Finset Progression

abbrev Part (d : ℕ) := Fin (d+1) ⊕ (Fin d ⊕ Fin d)

def embed (d : ℕ) : Part d → Index d :=
  Sum.elim Sum.inl (Sum.elim (fun i => .inr (.inl i))
    (fun j => .inr (.inr (.inl j))))

private theorem injection (d : ℕ) : Function.Injective (embed d) := by
  rintro (i|i|i) (j|j|j) h <;> simp [embed] at h ⊢ <;> exact h

variable {d g q e : ℕ}

private theorem content (p : Parameters d g q e) (fit : e≤q) :
    (∑ z, (boxes d g q e (embed d z)).count false)=(d-1)*q+2*e ∧
    (∑ z, (boxes d g q e (embed d z)).count true)=vertical d q e := by
  have zero (i : Fin (d+1)) : i.val=0 ↔ i=0 :=
    ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  have first : (∑ i : Fin (d+1), (row d g q e i.val).count false)=(d-1)*q+2*e := by
    simp only [row,Block.count,if_true,mul_one,zero]
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_ite_eq',
      if_pos (mem_univ _)]
    linarith only [congrArg (fun z => (d-1)*z) (Nat.sub_add_cancel fit),
      congrArg (fun z => z*e) p.toScale.step]
  have single (i : Fin d) :
      (left d g q e i.val).count true+(right d g q e i.val).count true=peak d q e := by
    simp only [left,right,Block.count,if_true,mul_one,peak]
    linarith only [congrArg (fun z => e*z) (Nat.sub_add_cancel i.isLt.le),
      congrArg (fun z => d*z) (Nat.sub_add_cancel fit)]
  have total : (∑ i : Fin d, (left d g q e i.val).count true)+
      (∑ i : Fin d, (right d g q e i.val).count true)=vertical d q e := by
    rw [← sum_add_distrib,sum_congr rfl (fun i _ => single i),sum_const,smul_eq_mul,
      card_univ,Fintype.card_fin,vertical]
  simp only [boxes,embed,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,first]
  constructor
  · simp [left,right,Block.count]
  · simpa [row,Block.count] using total

private theorem core_positive (p : Parameters d g q e) (fit : e≤q) :
    RealSplit (base d g q e) (board d g) (short d g) (long d g)
      ((d-1)*q+2*e) (vertical d q e) := by
  have narrow (i : Part d) :
      (boxes d g q e (embed d i)).right (short d g) (long d g)≤base d g q e := by
    rcases i with i|i|i
    · exact (row_width p i.val).trans (edgeR_mono _ _ _ _ (Nat.lt_succ_iff.mp i.isLt))
    · exact (left_width d g q e i.val).trans_le
        ((next p i.val).trans (edgeR_mono _ _ _ _ i.isLt.le))
    · exact (right_width i.isLt.le g q e).le
  let f := (Fintype.equivFin (Part d)).symm
  have layout : Layout (base d g q e) (board d g) (short d g) (long d g)
      ((d-1)*q+2*e) (vertical d q e) (boxes d g q e ∘ embed d ∘ f) := by
    refine ⟨?_,?_,fun i => ⟨narrow _,(inside p fit _).2⟩,
      fun i j ne => separate p _ _ (fun h => ne (f.injective (injection d h)))⟩
    · exact (f.sum_comp (fun i => (boxes d g q e (embed d i)).count false)).trans
        (content p fit).1
    · exact (f.sum_comp (fun i => (boxes d g q e (embed d i)).count true)).trans
        (content p fit).2
  exact layout.sound

theorem core (a : Scale d g) (small : e+2≤d) (fit : e≤q)
    (strict : 0<e → q<g) :
    RealSplit (d*q*short d g+e*long d g) (board d g) (short d g) (long d g)
      ((d-1)*q+2*e) (vertical d q e) := by
  rcases eq_zero_or_pos e with z|pos
  · subst e
    have goal := (a.complete.across q).sound
    simpa only [vertical,peak,mul_zero,zero_mul,add_zero,
      show q*(d*short d g)=d*q*short d g by ring,
      show q*(d*d)=d*(d*q) by ring,mul_comm q (d-1)] using goal
  have eq : base d g q e=d*q*short d g+e*long d g := by
    unfold base edgeR edge
    rw [← mul_add,Nat.sub_add_cancel fit]
  rw [← eq]
  exact core_positive ⟨a,pos,small,strict pos⟩ fit

#print axioms core
end PalletLoading.Support.Sampling.Profile.Stairs.Blueprint
