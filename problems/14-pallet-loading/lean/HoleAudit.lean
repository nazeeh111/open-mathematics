import HoleReal
import HoleNormalize

/-! Interface checks. The placement system permits zero-weight
placements on the vacancy and requires load zero there. Dropping those
indices recovers a family supported in the mask. -/

namespace PalletLoading.Hole
open Lines Grids Finset

variable {W H a b x y n : ℕ}

/-- Legal integral placements with arbitrary nonnegative real
weights. Exactly one prescribed cell has load zero. -/
def Weighted (W H a b x y : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P : I → Box) (c : I → ℝ),
    (∀ i, ((P i).w=a ∧ (P i).h=b) ∨ ((P i).w=b ∧ (P i).h=a)) ∧
    (∀ i, (P i).x+(P i).w≤W ∧ (P i).y+(P i).h≤H) ∧
    (∀ i, 0≤c i) ∧
    (∀ z∈(board W H).cells, (∑ i, if z∈(P i).cells then c i else 0) =
      if z=(x,y) then 0 else 1)

theorem weighted_iff (ha : 0<a) (hb : 0<b) (hx : x<W) (hy : y<H) :
    Weighted W H a b x y ↔ Fractional a b (mask W H x y) := by
  classical
  constructor
  · rintro ⟨I,t,P,c,d,room,nonneg,full⟩
    let J := {i : I // 0<c i}
    have hit : (x,y)∈(board W H).cells := by simp [board,Box.cells,Box.xs,Box.ys,axis_mem,hx,hy]
    have nohit (j : J) : (x,y)∉(P j.val).cells := by
      intro mem
      let f (i) := if (x,y)∈(P i).cells then c i else 0
      have pos (i) (_ : i∈(univ : Finset I)) : 0≤f i := by
        unfold f
        split
        · exact nonneg i
        · exact le_rfl
      have upper := single_le_sum pos (mem_univ j.val)
      have total := full _ hit
      rw [if_pos rfl] at total
      have bound := upper.trans_eq total
      unfold f at bound
      rw [if_pos mem] at bound
      exact not_lt_of_ge bound j.property
    refine ⟨J,inferInstance,fun i => P i.val,fun i => c i.val,fun i => d _,
      ?_,fun i => nonneg _,?_⟩
    · intro i z hz
      refine mem_erase.mpr ⟨fun e => nohit i (e ▸ hz),?_⟩
      have w := room i.val
      simp only [board,Box.cells,Box.xs,Box.ys,mem_product,axis_mem] at hz ⊢
      omega
    · intro z hz
      obtain ⟨neq,belongs⟩ := mem_erase.mp hz
      let f (i) := if z∈(P i).cells then c i else 0
      have unused : ∑ i : {i : I // ¬0<c i}, f i=0 := by
        apply sum_eq_zero
        intro i _
        have zero := le_antisymm (le_of_not_gt i.property) (nonneg i)
        simp [f,zero]
      have eq := Fintype.sum_subtype_add_sum_subtype (fun i => 0<c i) f
      rw [unused,add_zero] at eq
      have total := full z belongs
      rw [if_neg neq] at total
      exact eq.trans total
  · rintro ⟨I,t,P,c,h⟩
    refine ⟨I,t,P,c,h.shape,?_,h.nonneg,?_⟩
    · intro i
      have shape := h.shape i
      unfold Waste.Word.Shape at shape
      have far : ((P i).x+(P i).w-1,(P i).y+(P i).h-1)∈(P i).cells := by
        simp only [Box.cells,Box.xs,Box.ys,mem_product,axis_mem]
        omega
      have := in_mask.mp (h.inside i far)
      omega
    · intro z hz
      split
      · rename_i eq
        exact sum_eq_zero fun i _ => if_neg (fun mem => (mem_erase.mp (h.inside i mem)).1 eq)
      · rename_i ne
        exact h.full z (mem_erase.mpr ⟨ne,hz⟩)

theorem exact_mask (ha : 0<a) (hb : 0<b) (hx : x<W) (hy : y<H) :
    (Weighted W H a b x y ↔ Integral a b (mask W H x y)) ∧
    (Weighted W H a b x y ↔ Mosaic W H a b x y 8) ∧
    (Weighted W H a b x y ↔ fixed W H a b x y=true) := by
  have w := weighted_iff ha hb hx hy
  have i := w.trans (fractional_iff ha hb hx hy)
  exact ⟨i,w.trans (grids_iff ha hb hx hy),i.trans (fixed_iff ha hb hx hy)⟩

theorem weighted_real (ha : 0<a) (hb : 0<b) (hx : x<W) (hy : y<H)
    (area : W*H=n*(a*b)+1) :
    Weighted W H a b x y ↔ Avoid W H a b n x y :=
  (weighted_iff ha hb hx hy).trans (real_fixed ha hb hx hy area).symm

theorem original (A B u v n : ℕ) (hu : 0<u) (hv : 0<v) (hn : 0<n)
    (area : let g := u.gcd v
            (A/g)*(B/g)=n*((u/g)*(v/g))+1) :
    (RealPacks A B u v n ↔ single A B u v n=true) ∧
    (RealPacks A B u v n ↔ Cert A B u v 8 (n*(u*v))) := by
  have h : spare A B u v n := area
  exact ⟨((single_iff hu hv hn).trans (and_iff_right h)).symm,eight_grids hu hv hn h⟩

#print axioms weighted_iff
#print axioms exact_mask
#print axioms weighted_real
#print axioms original
end PalletLoading.Hole
