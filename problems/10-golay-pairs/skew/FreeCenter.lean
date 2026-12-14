import SkewConjecture

/-! Removing the central coefficient preserves all nonzero lag sums. -/
open GolayDivision Finset
namespace GolaySkew
noncomputable section
set_option maxHeartbeats 5000000
set_option Elab.async false

def freeCenter (t : ℤ) (x : R) : Prop := ∀ i : ℤ, 2*i≠t → x i= -x (t-i)

lemma gram_lags {x y : R} {w : ℕ} (h : x*rev x+y*rev y=(w:R)) :
    ordinary x y := by
  intro k hk
  rw [←revDot,←revDot,mul_comm (rev x),mul_comm (rev y),←Finsupp.add_apply]
  rw [h,AddMonoidAlgebra.natCast_def,Finsupp.single_eq_of_ne (ne_of_lt hk)]

lemma remove_center {j : ℤ} {z : R} (hz : skew (2*j) z) (c : ℤ) :
    let b : R := AddMonoidAlgebra.single j c
    (z+b)*rev (z+b)=z*rev z + (AddMonoidAlgebra.single 0 (c*c) : R) := by
  dsimp only
  have e : z*rev (AddMonoidAlgebra.single j c : R) +
        (AddMonoidAlgebra.single j c : R)*rev z=0 := by
    ext i
    rw [Finsupp.add_apply,rev_single,AddMonoidAlgebra.mul_single_apply,
      AddMonoidAlgebra.single_mul_apply,rev_apply]
    change _ = (0:ℤ)
    have u := hz (i - -j)
    rw [u,show 2*j-(i- -j)= -(-j+i) by omega]
    ring
  rw [map_add,add_mul,mul_add,mul_add]
  rw [add_assoc,←add_assoc (z*rev (AddMonoidAlgebra.single j c : R)),
    e,zero_add,rev_single,AddMonoidAlgebra.single_mul_single,add_neg_cancel]

theorem free_bound {x y : R} {t : ℤ}
    (hx : ternary x) (hy : ternary y) (ho : ordinary x y) (hf : freeCenter t x) :
    x.support.card+y.support.card ≤ 5 := by
  by_cases hs : skew t x
  · rcases skew_classification hx hy ho hs with ⟨rfl,h⟩|⟨h,_⟩
    · rw [Finsupp.support_zero,card_empty];omega
    · omega
  unfold skew at hs
  push_neg at hs
  obtain ⟨j,hj⟩ := hs
  have tj : 2*j=t := by by_contra h; exact hj (hf _ h)
  subst t
  have nj : x j≠0 := fun h => hj (by rw [show 2*j-j=j by omega,h,neg_zero])
  let b : R := AddMonoidAlgebra.single j (x j)
  let z := x-b
  have zj : z j=0 := by
    change x j-Finsupp.single j (x j) j=0
    rw [Finsupp.single_eq_same,sub_self]
  have zi (i : ℤ) (hi : i≠j) : z i=x i := by
    change x i-Finsupp.single j (x j) i=x i
    rw [Finsupp.single_eq_of_ne (Ne.symm hi),sub_zero]
  have tern : ternary z := by
    intro i
    by_cases h : i=j
    · exact Or.inr (Or.inl (h.symm ▸ zj))
    rw [zi i h]; exact hx i
  have hz : skew (2*j) z := by
    intro i
    by_cases h : i=j
    · subst i; rw [show 2*j-j=j by omega,zj,neg_zero]
    rw [zi i h,zi _ (by omega)]
    exact hf i (by omega)
  have eq : x=z+b := (sub_add_cancel x b).symm
  have cc : x j*x j=1 := by
    rcases hx j with h|h|h
    · rw [h]; decide
    · contradiction
    · rw [h]; decide
  have ex : x*rev x=z*rev z+1 := by
    calc
      _ = (z+b)*rev (z+b) := congrArg (fun w => w*rev w) eq
      _ = _ := by
        have v:=remove_center hz (x j)
        dsimp only at v
        rw [cc] at v
        exact v
  have hp : 0 < x.support.card := card_pos.mpr ⟨j,Finsupp.mem_support_iff.mpr nj⟩
  have r : z*rev z+y*rev y=(((x.support.card+y.support.card)-1:ℕ):R) := by
    refine add_right_cancel (b:=(1:R)) ?_
    have g:=ordinary_gram ho hx hy
    rw [ex,add_right_comm] at g
    rw [←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    exact g
  letI : DecompositionMonoid A := decompose
  have alt:=skew_alternative tern hy hz r
  omega

#print axioms free_bound
end
end GolaySkew
