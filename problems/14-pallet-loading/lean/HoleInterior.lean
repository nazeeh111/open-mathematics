import HoleCharge

/-! The local obstruction for an arbitrary real weighting.
A positive tile covering the first interior neighbor must overlap
the full load above a flank of a boundary vacancy. -/
namespace PalletLoading.Hole
open Lines Grids Finset

variable {a b W H x y : ℕ} {I : Type} [Fintype I] {Z : I → Box}
  {S : Finset Cell} {c : I → ℝ} {z : Cell}

theorem Exact.hit (h : Exact a b S Z c) (hit : z∈S) :
    ∃ i, 0<c i ∧ z∈(Z i).cells := by
  by_contra! fail
  have bad : load Z c z≤0 := by
    apply sum_nonpos
    intro i _
    by_cases pos : 0<c i
    · rw [if_neg (fail _ pos)]
    · split <;> exact le_of_not_gt (by first | assumption | exact lt_irrefl _)
  rw [h.full _ hit] at bad
  exact absurd bad (by norm_num)

theorem Exact.turn (h : Exact a b (mask W H x y) Z c) :
    Exact a b (mask H W y x) (Grids.turn ∘ Z) c := by
  have flipped (i j) : (j,i)∈mask H W y x ↔ (i,j)∈mask W H x y := by
    rw [in_mask,in_mask]
    tauto
  have eq (s : I) (i j : ℕ) :
      (j,i)∈((Grids.turn ∘ Z) s).cells ↔ (i,j)∈(Z s).cells := by
    simp only [Function.comp_apply,Grids.turn,Box.cells,Box.ys,Box.xs,mem_product]
    exact and_comm
  refine ⟨?_,?_,h.nonneg,?_⟩
  · intro i
    have := h.shape i
    simp only [Function.comp_apply,Grids.turn,Waste.Word.Shape] at this ⊢
    tauto
  · rintro s ⟨j,i⟩ hit
    exact (flipped i j).mpr (h.inside _ ((eq s i j).mp hit))
  · rintro ⟨j,i⟩ hit
    have g := h.full _ ((flipped i j).mp hit)
    simpa only [load,eq] using g

theorem Exact.large (ha : 1<a) (hb : 1<b) (h : Exact a b (mask W H x y) Z c)
    (hx : x<W) (hy : y<H) (size : 1<W*H) : 1<W ∧ 1<H := by
  have pos : 0<(mask W H x y).card := by rw [mask_size hx hy]; omega
  obtain ⟨⟨i,j⟩,hit⟩ := card_pos.mp pos
  obtain ⟨s,_,cell⟩ := h.hit hit
  have shape := h.shape s
  unfold Waste.Word.Shape at shape
  have far : ((Z s).x+(Z s).w-1,(Z s).y+(Z s).h-1)∈(Z s).cells := by
    simp only [Box.cells,Box.xs,Box.ys,mem_product,axis_mem]
    omega
  have := in_mask.mp (h.inside _ far)
  omega

theorem Exact.no_edge (ha : 1<a) (hb : 1<b) (h : Exact a b (mask W H x y) Z c)
    (hx : x<W) (hy : y<H) (height : 1<H) (edge : y=0 ∨ y+1=H) : False := by
  let j := if y=0 then 1 else y-1
  have near : (y=0 ∧ j=1) ∨ (y+1=H ∧ j+1=y) := by unfold j; split <;> omega
  obtain ⟨t,positive,ht⟩ := h.hit (z:=(x,j)) (in_mask.mpr (by omega))
  obtain ⟨xt,jt⟩ := mem_product.mp ht
  have w : 1<(Z t).w := by have := h.shape t; unfold Waste.Word.Shape at this; omega
  let i := if x=(Z t).x then x+1 else x-1
  have loc : i∈(Z t).xs ∧ i≠x := by
    have g := axis_mem.mp xt
    rw [Box.xs,axis_mem]
    unfold i
    split <;> omega
  have inside : (i,j)∈(Z t).cells := mem_product.mpr ⟨loc.1,jt⟩
  have right := h.inside _ inside
  have left : (i,y)∈mask W H x y := in_mask.mpr
    ⟨Or.inl loc.2,(in_mask.mp right).2.1,hy⟩
  have notleft : (i,y)∉(Z t).cells := by
    intro bad
    have hole : (x,y)∈(Z t).cells := mem_product.mpr ⟨xt,(mem_product.mp bad).2⟩
    exact (mem_erase.mp (h.inside t hole)).1 rfl
  have increase : load Z c (i,y)<load Z c (i,j) := by
    apply sum_lt_sum
    · intro s _
      by_cases hit : (i,y)∈(Z s).cells
      · obtain ⟨xi,yi⟩ := mem_product.mp hit
        have tall : 1<(Z s).h := by have := h.shape s; unfold Waste.Word.Shape at this; omega
        have top : (i,(Z s).y+(Z s).h-1)∈(Z s).cells :=
          mem_product.mpr ⟨xi, by rw [Box.ys,axis_mem]; omega⟩
        have endrow := in_mask.mp (h.inside _ top)
        have start := axis_mem.mp yi
        have both : (i,j)∈(Z s).cells :=
          mem_product.mpr ⟨xi, by rw [Box.ys,axis_mem]; omega⟩
        rw [if_pos hit,if_pos both]
      rw [if_neg hit]
      split
      · exact h.nonneg s
      · exact le_rfl
    · exact ⟨t,mem_univ _,by rw [if_pos inside,if_neg notleft]; exact positive⟩
  rw [h.full _ left,h.full _ right] at increase
  exact lt_irrefl _ increase

def Position (W H a b x y : ℕ) : Prop :=
  0<x ∧ x+1<W ∧ 0<y ∧ y+1<H ∧ Sign a W H x y ∧ Sign b W H x y

instance : Decidable (Position W H a b x y) := by
  unfold Position Sign
  infer_instance

theorem necessary (ha : 1<a) (hb : 1<b) (hx : x<W) (hy : y<H) (size : 1<W*H)
    (h : Fractional a b (mask W H x y)) : Position W H a b x y := by
  obtain ⟨I,i,Z,c,q⟩ := h
  obtain ⟨wp,hp⟩ := q.large ha hb hx hy size
  have hor := q.turn.no_edge ha hb hy hx wp
  have ver := q.no_edge ha hb hx hy hp
  exact ⟨Nat.pos_of_ne_zero (fun e => hor (.inl e)),
    lt_of_le_of_ne (show x+1≤W from hx) (fun e => hor (.inr e)),
    Nat.pos_of_ne_zero (fun e => ver (.inl e)),
    lt_of_le_of_ne (show y+1≤H from hy) (fun e => ver (.inr e)),
    q.sign hx hy ha (.inl rfl),q.sign hx hy hb (.inr rfl)⟩

#print axioms Exact.no_edge
#print axioms necessary
end PalletLoading.Hole
