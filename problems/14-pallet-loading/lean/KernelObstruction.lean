import KernelFill
import ThreeSquares

/-! A unit vacancy cannot lie on a horizontal boundary if both tile
sides exceed one. For sides at least three, one tile-area period plus
one unit in height forces exactly this obstruction at the area floor,
even for an arbitrary number of periods in width. -/

namespace PalletLoading.Waste.Edge
open Finset Grids Lines

variable {a b W H n m : ℕ} {Z : Fin n → Box} {x y : ℕ}

private theorem no_edge (ha : 1<a) (hb : 1<b) (height : 1<H)
    (ok : Good Z W H a b) (one : missing Z W H={(x,y)})
    (edge : y=0 ∨ y+1=H) : False := by
  have missingOne : (x,y)∈missing Z W H := by rw [one]; simp
  have empty := (mem_sdiff.mp missingOne).2
  have boardPoint := (mem_sdiff.mp missingOne).1
  simp only [board,Box.cells,Box.xs,Box.ys,mem_product,axis_mem] at boardPoint
  have occupied (i j : ℕ) (l : i<W) (r : j<H) (diff : i≠x ∨ j≠y) :
      ∃ t, (i,j)∈(Z t).cells := by
    have hit : (i,j) ∈ cover Z := by
      by_contra bad
      have h : (i,j) ∈ missing Z W H :=
        mem_sdiff.mpr ⟨by simp [board,Box.cells,Box.xs,Box.ys,axis_mem,l,r],bad⟩
      rw [one,mem_singleton,Prod.ext_iff] at h
      exact diff.elim (fun g => g h.1) (fun g => g h.2)
    obtain ⟨t,_,mem⟩ := mem_biUnion.mp hit
    exact ⟨t,mem⟩
  let j := if y=0 then 1 else y-1
  have near : (y=0 ∧ j=1) ∨ (y+1=H ∧ j+1=y) := by unfold j; split <;> omega
  obtain ⟨t,ht⟩ := occupied x j (by omega) (by omega) (by omega)
  obtain ⟨hx,hj⟩ := mem_product.mp ht
  have w : 1<(Z t).w := by have := ok.dir t; omega
  let i := if x=(Z t).x then x+1 else x-1
  have newX : i∈(Z t).xs ∧ i≠x := by
    have g := axis_mem.mp hx
    rw [Box.xs,axis_mem]
    unfold i
    split <;> omega
  have bound := axis_mem.mp (ok.xL t newX.1)
  obtain ⟨s,hs⟩ := occupied i y (by omega) (by omega) (Or.inl newX.2)
  obtain ⟨hi,hy⟩ := mem_product.mp hs
  have ne : t≠s := by
    intro e
    subst s
    exact empty (mem_biUnion.mpr ⟨t,mem_univ _,mem_product.mpr ⟨hx,hy⟩⟩)
  have high : 1<(Z s).h := by have := ok.dir s; omega
  have top : (Z s).y+(Z s).h≤H := by
    have z : (Z s).y+(Z s).h-1∈(Z s).ys := by rw [Box.ys,axis_mem]; omega
    have := axis_mem.mp (ok.yL s z)
    omega
  have inside : j∈(Z s).ys := by
    have := axis_mem.mp hy
    rw [Box.ys,axis_mem]
    omega
  exact disjoint_left.mp (ok.sep t s ne)
    (show (i,j)∈(Z t).cells from mem_product.mpr ⟨newX.1,hj⟩)
    (mem_product.mpr ⟨hi,inside⟩)

private theorem base (hm : 2<m) (side : m=a ∨ m=b) (ok : Good Z W H a b)
    (one : missing Z W H={(x,y)}) (u : W%m=1) (v : H%m=1) : y%m=0 := by
  rcases ok.blocks side (by omega : 0<m) with upper|lower
  · have z : (0,0)∈upperBlock W H m := by simp [upperBlock,axis_mem,u,v]
    have e := upper z
    rw [shadow,one,image_singleton,mem_singleton,Prod.ext_iff] at e
    exact e.2.symm
  · have size := (card_le_card lower).trans card_image_le
    rw [lowerBlock,card_product,axis_card,axis_card,u,v,one,card_singleton] at size
    have strong := Nat.mul_le_mul (show 2≤m-1 by omega) (show 2≤m-1 by omega)
    omega

theorem forbidden (ha : 2<a) (hb : 2<b) (cop : a.Coprime b) (m : ℕ) :
    ¬RealPacks (m*(a*b)+1) (a*b+1) a b (m*(a*b+1)+1) := by
  intro h
  obtain ⟨Z,g⟩ := integer_boxes h
  have count := g.waste (K:=1) (by ring)
  obtain ⟨⟨x,y⟩,one⟩ := card_eq_one.mp count
  have bounds := (mem_sdiff.mp (show (x,y)∈missing Z (m*(a*b)+1) (a*b+1) by rw [one]; simp)).1
  simp only [board,Box.cells,Box.xs,Box.ys,mem_product,axis_mem] at bounds
  have rem (s : ℕ) (div : s∣a*b) (pos : 2<s) (k : ℕ) : (k*(a*b)+1)%s=1 := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right div _),
      zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
  have r := rem a (dvd_mul_right _ _) ha
  have s := rem b (dvd_mul_left _ _) hb
  have dy : a*b∣y := cop.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mod_eq_zero (base ha (Or.inl rfl) g one (r m) (by simpa using r 1)))
    (Nat.dvd_of_mod_eq_zero (base hb (Or.inr rfl) g one (s m) (by simpa using s 1)))
  have hp := Nat.mul_pos (show 0<a by omega) (show 0<b by omega)
  apply no_edge (by omega) (by omega) (by omega) g one
  rcases Nat.eq_zero_or_pos y with z|pos
  · exact Or.inl z
  · have := Nat.le_of_dvd pos dy
    omega

/-- The whole board except one boundary column can be tiled by two
rectangular arrays. The area count one higher is impossible. -/
theorem exact_count (ha : 2<a) (hb : 2<b) (cop : a.Coprime b) (m n : ℕ) :
    RealPacks (m*(a*b)+1) (a*b+1) a b n ↔ n≤m*(a*b+1) := by
  constructor
  · intro fit
    by_contra bad
    exact forbidden ha hb cop m (Samples.restrict fit (by omega))
  intro le
  have pos : 0<b := by omega
  have fill : Fill a b (a*b+1) := by
    apply (filling_iff pos cop).mp
    unfold filling
    rw [decide_eq_true_eq]
    have upper := Int.emod_lt_of_pos (((a*b+1:ℕ):ℤ)*inv b a) (show (0:ℤ)<b by omega)
    apply le_trans (Nat.mul_le_mul_right _ (show ((((a*b+1:ℕ):ℤ)*inv b a)%b).toNat≤b by omega))
    rw [mul_comm]
    omega
  have c := (fill.strip m).enlarge (Nat.le_succ _) le_rfl
  rw [show m*(a*b)*(a*b+1)=m*(a*b+1)*(a*b) by ring] at c
  exact Samples.restrict (c.sound (by omega) pos) le

example : ¬RealPacks 13 13 3 4 14 := forbidden (by decide : 2<3) (by decide : 2<4) (by decide) 1

#print axioms forbidden
#print axioms exact_count
end PalletLoading.Waste.Edge
