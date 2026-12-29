import HoleInterior

/-! Coprimality follows even for real weights. Compare the color
sums on the exceptional row and one ordinary row. Every tile has
width divisible by the common divisor, and the two complete rows
of the pallet would have identical sums. -/
namespace PalletLoading.Hole
open Lines Grids Finset

variable {m a b W H x y L r j : ℕ}

private theorem period (hr : r<m) (div : m∣L) (x : ℕ) :
    ∑ i∈axis x L, mark m r i=0 := by
  obtain ⟨d,rfl⟩ := div
  induction d with
  | zero => simp [mark_sum,res,axis]
  | succ d ih =>
    have split : axis x (m*(d+1))=axis x (m*d) ∪ axis (x+m*d) m := by
      ext z
      rw [mem_union,axis_mem,axis_mem,axis_mem,mul_add,mul_one]
      omega
    have sep : Disjoint (axis x (m*d)) (axis (x+m*d) m) := by
      rw [disjoint_left]
      intro i h g
      rw [axis_mem] at h g
      omega
    rw [split,sum_union sep,ih,zero_add,mark_sum,axis_card,one_hit _ _ _ hr]
    simp

private def deltaRow (y j i : ℕ) : ℤ := (if i=y then 1 else 0)-(if i=j then 1 else 0)

private def difference (m r y j : ℕ) (z : Cell) := mark m r z.1 * deltaRow y j z.2

private theorem on_box (m r y j : ℕ) (p : Box) :
    ∑ z∈p.cells, difference m r y j z =
    (∑ i∈p.xs, mark m r i) * (∑ i∈p.ys, deltaRow y j i) := by
  rw [Box.cells,sum_product]
  simp only [difference,← mul_sum,← sum_mul]

theorem Fractional.coprime (ha : 1<a) (hb : 1<b) (hx : x<W) (hy : y<H) (size : 1<W*H)
    (h : Fractional a b (mask W H x y)) : a.Coprime b := by
  obtain ⟨I,t,Z,c,p⟩ := h
  have height := (p.large ha hb hx hy size).2
  let j := if y=0 then 1 else 0
  have jh : j<H ∧ y≠j := by unfold j; split <;> omega
  let m := a.gcd b
  have pos : 0<m := Nat.gcd_pos_of_pos_left b (by omega)
  have div (i : I) : m∣(Z i).w := by
    rcases p.shape i with ⟨e,_⟩|⟨e,_⟩
    · rw [e]
      exact Nat.gcd_dvd_left _ _
    · rw [e]
      exact Nat.gcd_dvd_right _ _
  have z := p.balance (difference m (x%m) y j) (by
    intro i
    rw [on_box,Box.xs,period (Nat.mod_lt x pos) (div i),zero_mul])
  have hit : (x,y)∈(board W H).cells := by
    simp [board,Box.cells,Box.xs,Box.ys,axis_mem,hx,hy]
  have eq := add_sum_erase (board W H).cells (difference m (x%m) y j) hit
  have rows : ∑ i∈(board W H).ys, deltaRow y j i=0 := by
    simp [deltaRow,Box.ys,board,sum_sub_distrib,sum_ite_eq',axis_mem,hy,jh.1]
  unfold mask at z
  rw [z,add_zero,on_box,rows,mul_zero] at eq
  simp only [difference,mark,deltaRow,if_true,if_neg jh.2,sub_zero,mul_one] at eq
  change m=1
  omega

#print axioms Fractional.coprime
end PalletLoading.Hole
