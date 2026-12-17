import LineBalance
import ResidueTable

/-! Intersections of samples of columns and rows. These bounds start
from arbitrary real packings with independent choices of orientation. -/

namespace PalletLoading.Samples
open Finset Lines Grids

variable {n a b W H i j d p F G K : ℕ} {Z : Fin n → Box}

def cols (W b i : ℕ) := res b i (axis 0 W)
def flipped (Z : Fin n → Box) : Fin n → Box := fun k => (Z k).flip

/-- Long and short incidences in one column. -/
theorem line (g : Good Z W H a b) (ne : a ≠ b) (x : ℕ) :
    a*count Z x b + b*count Z x a ≤ H := by
  rw [← g.by_width ne x]
  have sub : (active Z x).biUnion (fun i => (Z i).ys) ⊆ axis 0 H := by
    intro y h
    obtain ⟨i,_,hy⟩ := mem_biUnion.mp h
    exact g.yL i hy
  have dis : (↑(active Z x) : Set (Fin n)).PairwiseDisjoint (fun i => (Z i).ys) := by
    intro i hi j hj h
    change Disjoint (Z i).ys (Z j).ys
    rw [disjoint_left]
    intro y yi yj
    exact disjoint_left.mp (g.sep i j h)
      (mem_product.mpr ⟨(mem_filter.mp hi).2,yi⟩ : (x,y) ∈ (Z i).cells)
      (mem_product.mpr ⟨(mem_filter.mp hj).2,yj⟩)
  have e := card_le_card sub
  rw [card_biUnion dis,axis_card] at e
  simpa only [Box.ys,axis_card] using e

theorem orientation (g : Good Z W H a b) (ne : a ≠ b) :
    total Z b + total (flipped Z) b = n := by
  have eq : total (flipped Z) b = total Z a := by
    unfold total
    refine sum_congr rfl fun k _ => ?_
    rcases g.dir k with ⟨u,v⟩|⟨u,v⟩ <;> simp [flipped,Box.flip,u,v,ne,ne.symm]
  rw [eq,g.tile_total ne]

private theorem hits (g : Good Z W H a b) (i : ℕ) :
    ∑ x ∈ cols W b i, count Z x a =
    ∑ k : Fin n, if (Z k).w=a then (res b i (Z k).xs).card else 0 := by
  unfold count cols
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : (Z k).w=a
  · simp only [h,and_true,if_true]
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    have eq : (res b i (axis 0 W)).filter (fun x => x ∈ (Z k).xs) =
        res b i (Z k).xs := by
      ext x
      simp only [res,mem_filter]
      exact ⟨fun r => ⟨r.2,r.1.2⟩,fun r => ⟨⟨g.xL k r.1,r.2⟩,r.1⟩⟩
    rw [eq]
  · simp [h]

private theorem ink_box (q : Box) (b i j : ℕ) :
    (∑ z ∈ q.cells, ink b i z.1 * ink b j z.2) =
    ((res b i q.xs).card : ℤ) * (res b j q.ys).card := by
  unfold Box.cells
  rw [sum_product]
  simp only [← mul_sum,← sum_mul,ink_count]

/-- At most one orientation accounts for any occupied intersection. -/
theorem incidence (g : Good Z W H a b) (ne : a ≠ b) (hi : i<b) (hj : j<b) :
    tab (missing Z W H) b i j + (∑ x ∈ cols W b i, count Z x a) +
      (∑ y ∈ cols H b j, count (flipped Z) y a) =
      (cols W b i).card * (cols H b j).card := by
  have gf : Good (flipped Z) H W a b := g.flip
  have cover_sum : (∑ z ∈ cover Z, ink b i z.1 * ink b j z.2) =
      ((∑ x ∈ cols W b i, count Z x a : ℕ) : ℤ) +
      (∑ y ∈ cols H b j, count (flipped Z) y a : ℕ) := by
    rw [hits g,hits gf]
    unfold cover
    rw [sum_biUnion (by intro k _ l _ h; exact g.sep k l h)]
    simp only [Nat.cast_sum,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [ink_box]
    rcases g.dir k with ⟨u,v⟩|⟨u,v⟩
    · simp [flipped,Box.flip,Box.xs,Box.ys,u,v,ne.symm,one_hit _ _ j hj]
    · simp [flipped,Box.flip,Box.xs,Box.ys,u,v,ne.symm,one_hit _ _ i hi]
  have e := sum_sdiff g.sub (f:=fun z => ink b i z.1 * ink b j z.2)
  rw [cover_sum,ink_box] at e
  change (∑ z ∈ missing Z W H, ink b i z.1 * ink b j z.2) + _ = _ at e
  rw [← tab_ink,← add_assoc] at e
  change (_:ℤ) = ((cols W b i).card:ℤ) * (cols H b j).card at e
  exact_mod_cast e

/-- A supporting inequality for all one-dimensional line counts. -/
def Support (L a b d p F : ℕ) : Prop :=
  ∀ u v : ℕ, a*u + b*v ≤ L → d*u+p*v ≤ F

private theorem sampled (g : Good Z W H a b) (ne : a ≠ b) (hi : i<b)
    (h : Support H a b d p F) :
    d*total Z b + p*(∑ x ∈ cols W b i, count Z x a) ≤ (cols W b i).card*F := by
  have e : (∑ x ∈ cols W b i, (d*count Z x b + p*count Z x a)) ≤
      ∑ _ ∈ cols W b i, F := sum_le_sum fun x _ => h _ _ (line g ne x)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul] at e
  unfold cols at *
  rw [g.count_total hi] at e
  exact e

/-- A common slope gives a bound on the total count and the number
of holes in any pair of residues. -/
theorem projection (g : Good Z W H a b) (ne : a ≠ b) (hi : i<b) (hj : j<b)
    (h : Support H a b d p F) (w : Support W a b d p G) :
    d*n+p*((cols W b i).card*(cols H b j).card) ≤
    (cols W b i).card*F + (cols H b j).card*G + p*tab (missing Z W H) b i j := by
  have gf : Good (flipped Z) H W a b := g.flip
  have s := Nat.add_le_add (sampled g ne hi h) (sampled gf ne hj w)
  have e := congrArg (d * ·) (orientation g ne)
  dsimp only at e
  rw [mul_add] at e
  rw [← incidence g ne hi hj,mul_add,mul_add]
  omega

private theorem clean_corner {C : Finset (ℕ × ℕ)} (g : Good Z W H a b)
    (area : W*H=n*(a*b)+K) (small : K < C.card) :
    ∃ i j, (i,j) ∈ C ∧ tab (missing Z W H) b i j = 0 := by
  have h : ¬ C ⊆ shadow b (missing Z W H) := by
    intro sub
    have le : C.card ≤ (missing Z W H).card := le_trans (card_le_card sub) card_image_le
    rw [g.waste area] at le
    exact Nat.not_le.mpr small le
  obtain ⟨⟨i,j⟩,mem,no⟩ := not_subset.mp h
  refine ⟨i,j,mem,?_⟩
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_not_mem.mpr
  intro z hz
  have e := mem_filter.mp hz
  exact no (mem_image.mpr ⟨z,e.1,Prod.ext e.2.1 e.2.2⟩)

/-- If fewer cells are empty than high-high pairs, use one completely
covered intersection sample. Neither sample of lines has to be full. -/
theorem high_bound (pack : RealPacks W H a b n) (ne : a ≠ b) (hb : 0<b)
    (area : W*H=n*(a*b)+K) (small : K < W%b*(H%b))
    (h : Support H a b d p F) (w : Support W a b d p G) :
    d*n+p*((W/b+1)*(H/b+1)) ≤ (W/b+1)*F+(H/b+1)*G := by
  obtain ⟨Z,g⟩ := integer_boxes pack
  obtain ⟨x,y,mem,eq⟩ := clean_corner (C:=upperBlock W H b) g area
    (by rw [upperBlock,card_product,axis_card,axis_card]; exact small)
  simp only [upperBlock,mem_product,axis_mem,zero_add] at mem
  have hx := mem.1.2
  have hy := mem.2.2
  have xx := hx.trans (Nat.mod_lt _ hb)
  have yy := hy.trans (Nat.mod_lt _ hb)
  have xq : (cols W b x).card=W/b+1 := by
    have e := residue_count xx W
    rw [if_pos hx] at e
    unfold cols
    omega
  have yq : (cols H b y).card=H/b+1 := by
    have e := residue_count yy H
    rw [if_pos hy] at e
    unfold cols
    omega
  simpa only [eq,xq,yq,mul_zero,add_zero] using projection g ne xx yy h w

theorem low_bound (pack : RealPacks W H a b n) (ne : a ≠ b) (hb : 0<b)
    (area : W*H=n*(a*b)+K) (small : K < (b-W%b)*(b-H%b))
    (h : Support H a b d p F) (w : Support W a b d p G) :
    d*n+p*((W/b)*(H/b)) ≤ (W/b)*F+(H/b)*G := by
  obtain ⟨Z,g⟩ := integer_boxes pack
  obtain ⟨x,y,mem,eq⟩ := clean_corner (C:=lowerBlock W H b) g area
    (by rw [lowerBlock,card_product,axis_card,axis_card]; exact small)
  simp only [lowerBlock,mem_product,axis_mem] at mem
  have hx := mem.1.1
  have hy := mem.2.1
  have xx : x<b := by have := Nat.mod_lt W hb; omega
  have yy : y<b := by have := Nat.mod_lt H hb; omega
  have xq : (cols W b x).card=W/b := by
    have e := residue_count xx W
    rw [if_neg (not_lt.mpr hx)] at e
    unfold cols
    omega
  have yq : (cols H b y).card=H/b := by
    have e := residue_count yy H
    rw [if_neg (not_lt.mpr hy)] at e
    unfold cols
    omega
  simpa only [eq,xq,yq,mul_zero,add_zero] using projection g ne xx yy h w

#print axioms high_bound
#print axioms low_bound

#print axioms incidence
#print axioms projection
end PalletLoading.Samples
