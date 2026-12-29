import SupportChecker
import LineBalance
import ThreeSquares

/-!
An orientation count from a full residue class of columns.

If fewer than b − W % b cells are vacant, one of the b − W % b
classes with exactly ⌊W/b⌋ columns is full. Every tile of width b
meets this class once. Tiles of width a contribute multiples of b
to its area. This constrains the very same orientation counts used
in the independent changes of length.
-/

namespace PalletLoading.Support
open Finset AxisChange Lines Grids

variable {n W H a b X Y u v K : ℕ} {Z : Fin n → Box} {o : Fin n → Bool}

/-- A full class of columns gives an equation without any uniqueness
assumption on the ways to fill a column. -/
theorem full_sample (g : Good Z W H a b) (ne : a ≠ b)
    (small : W%b + (missing Z W H).card < b) :
    ∃ j : ℕ, a*total Z b + b*j = W/b*H := by
  let D := axis (W%b) (b-W%b)
  let S := (missing Z W H).image (fun z => z.1%b)
  have few : S.card < D.card := by
    have le : S.card ≤ (missing Z W H).card := card_image_le
    rw [show D.card = b-W%b from axis_card _ _]
    omega
  obtain ⟨r,hr,free⟩ := not_subset.mp (fun h : D ⊆ S => (not_le.mpr few) (card_le_card h))
  obtain ⟨lo,hi⟩ := axis_mem.mp hr
  have lt : r<b := by omega
  have sz : (res b r (axis 0 W)).card = W/b := by
    have e := residue_count lt W
    rw [if_neg (not_lt.mpr lo)] at e
    omega
  have line (x) (hx : x ∈ res b r (axis 0 W)) :
      a*Lines.count Z x b + b*Lines.count Z x a = H := by
    rw [← g.by_width ne x]
    apply g.full (mem_filter.mp hx).1
    intro y _ hole
    exact free (mem_image.mpr ⟨(x,y),hole,(mem_filter.mp hx).2⟩)
  have h := sum_congr rfl line
  rw [sum_add_distrib,← mul_sum,← mul_sum,g.count_total lt,
    sum_const,smul_eq_mul,sz] at h
  exact ⟨_,h⟩

/-- Translate fixed orientation labels into disjoint sets of integer cells
while retaining both orientation counts. -/
theorem oriented_boxes (p : Oriented W H a b b a o) (ne : a ≠ b) :
    ∃ Z : Fin n → Box, Good Z W H a b ∧
      total Z b = count o false ∧ total Z a = count o true := by
  obtain ⟨x,y,fit,sep⟩ := p
  let B (i : Fin n) : Box := ⟨x i,y i,size a b (o i),size b a (o i)⟩
  refine ⟨B,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro i
    cases e : o i <;> simp [B,size,e]
  · intro i z hz
    have bound := (fit i).1
    simp only [B,Box.xs,axis_mem] at hz ⊢
    omega
  · intro i z hz
    have bound := (fit i).2
    simp only [B,Box.ys,axis_mem] at hz ⊢
    omega
  · intro i j ij
    rw [disjoint_left]
    intro z zi zj
    have order := sep i j ij
    simp only [B,Box.cells,Box.xs,Box.ys,mem_product,axis_mem] at zi zj
    omega
  · unfold total count
    refine sum_congr rfl fun i _ => ?_
    cases e : o i <;> simp [B,size,e,ne]
  · unfold total count
    refine sum_congr rfl fun i _ => ?_
    cases e : o i <;> simp [B,size,e,ne.symm]

/-- The original split passes all modular area bounds. Under every common
change of lengths with sufficiently little waste, it must also solve
the two full-column equations. Here k counts tiles of original width b. -/
theorem sampled_support (ha : 0<a) (hb : 0<b) (pack : RealPacks W H a b n) :
    ∃ k l : ℕ, k+l=n ∧ Compatible W H a b k l ∧
      ∀ X Y u v K : ℕ, FitsInto W a b X u v → FitsInto H a b Y u v →
        u ≠ v → X*Y=n*(u*v)+K → X%u+K<u → X%v+K<v →
        ∃ i j : ℕ, u*i+v*l = X/u*Y ∧ u*k+v*j = X/v*Y := by
  obtain ⟨o,p,h⟩ := compatible ha hb pack
  refine ⟨_,_,split o,h,?_⟩
  intro X Y u v K w t ne area smallU smallV
  obtain ⟨B,g,k,l⟩ := oriented_boxes (transport ha hb hb ha w (exchange t) p) ne
  have swap : Good B X Y v u := ⟨fun i => (g.dir i).symm,g.xL,g.yL,g.sep⟩
  have holes := g.waste area
  obtain ⟨i,hi⟩ := full_sample swap ne.symm (by rw [holes]; exact smallU)
  obtain ⟨j,hj⟩ := full_sample g ne (by rw [holes]; exact smallV)
  rw [l,add_comm] at hi
  rw [k] at hj
  exact ⟨i,j,hi,hj⟩

namespace Square109

/-- The short side becomes 12 along both axes. This clears the factors
4 and 3 in the two changes (3,5) and (4,7). The transformed board is
184 by 189 and the modular loss is 24 square units. -/
theorem narrow {k l : ℕ} (t : k+l=141) (h : Compatible 109 109 7 12 k l) :
    65≤k ∧ k≤76 := by
  have a : FitsInto 109 7 12 184 12 20 := (wall_le_iff (by decide) (by decide)).mp (by decide)
  have b : FitsInto 109 7 12 189 12 21 := (wall_le_iff (by decide) (by decide)).mp (by decide)
  have lower := h _ _ _ _ _ _ 12 (by decide) a b (Or.inr dvd_rfl) (Or.inl dvd_rfl)
  have upper := h _ _ _ _ _ _ 12 (by decide) b a (Or.inr dvd_rfl) (Or.inl dvd_rfl)
  change k*240+l*252+24 ≤ 34776 at lower
  change k*252+l*240+24 ≤ 34776 at upper
  omega

/-- A single empty cell in the square of side 46 leaves a full class
of 15 columns modulo 3 and one of 9 columns modulo 5. Together their
equations force k to be congruent to 3 modulo 15. -/
theorem residue {k l i j : ℕ} (t : k+l=141)
    (a : 3*i+5*l=15*46) (b : 3*k+5*j=9*46) : k%15=3 := by
  omega

theorem no_141 : ¬RealPacks 109 109 7 12 141 := by
  intro pack
  obtain ⟨k,l,t,h,all⟩ := sampled_support (by decide) (by decide) pack
  have w : FitsInto 109 7 12 46 3 5 := (wall_le_iff (by decide) (by decide)).mp (by decide)
  obtain ⟨i,j,a,b⟩ := all 46 46 3 5 1 w w (by decide) (by decide) (by decide) (by decide)
  have size := narrow t h
  have rem := residue t a b
  omega

/-- Four 35-tile grids surround the open central square of side 11. -/
def pinwheel : List Box :=
  [⟨0,0,60,49⟩,⟨60,0,49,60⟩,⟨49,60,60,49⟩,⟨0,49,49,60⟩]

theorem four_grids : Cert 109 109 7 12 4 (140*(7*12)) := by
  apply Samples.list_cert pinwheel
  · simp [pinwheel,Aligned]
  · simp [pinwheel,Within]
  · simp [pinwheel,List.pairwise_cons,Apart]

theorem exact_count (n : ℕ) : RealPacks 109 109 7 12 n ↔ n≤140 := by
  refine ⟨?_,Samples.restrict (four_grids.sound (by decide) (by decide))⟩
  intro h
  by_contra big
  exact no_141 (Samples.restrict h (by omega))

end Square109

#print axioms full_sample
#print axioms oriented_boxes
#print axioms sampled_support
#print axioms Square109.narrow
#print axioms Square109.residue
#print axioms Square109.no_141
#print axioms Square109.four_grids
#print axioms Square109.exact_count
end PalletLoading.Support
