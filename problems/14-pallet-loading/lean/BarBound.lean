import EmptyLines

/-! The modular bar bound, its equality case, and its use on real packings. -/
namespace PalletLoading.Lines
open Finset

variable {m W H n a b K : ℕ} {Z : Fin n → Box}

/-- Vacant area forced by one common side length. -/
def bar (W H m : ℕ) : ℕ :=
  min (W%m * (H%m)) ((m-W%m)*(m-H%m))

def ink (m i z : ℕ) : ℤ := if z%m=i then 1 else 0

theorem ink_count (m i : ℕ) (X : Finset ℕ) :
    ∑ z ∈ X, ink m i z = (res m i X).card := by
  simp [ink, ← sum_filter, res]

theorem residue_count {i : ℕ} (hi : i<m) (L : ℕ) :
    ((res m i (axis 0 L)).card : ℤ) =
    (L/m : ℕ) + if i<L%m then 1 else 0 := by
  have hm : 0<m := by omega
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases hL : L<m
    · rw [Nat.mod_eq_of_lt hL, Nat.div_eq_of_lt hL, ← ink_count]
      have he : ∑ z ∈ axis 0 L, ink m i z =
          ∑ z ∈ axis 0 L, if z=i then (1:ℤ) else 0 := by
        refine sum_congr rfl ?_
        intro z hz
        have : z<m := lt_trans (by simpa using (axis_mem.mp hz).2 : z<L) hL
        rw [ink, Nat.mod_eq_of_lt this]
      rw [he, sum_ite_eq']
      simp [axis_mem]
    · have h : m≤L := by omega
      have hp : L-m<L := by omega
      have hm' : L%m=(L-m)%m := by
        conv => lhs; rw [← Nat.sub_add_cancel h, Nat.add_mod_right]
      have hd : L/m=(L-m)/m+1 := by
        conv => lhs; rw [← Nat.sub_add_cancel h, Nat.add_div_right _ hm]
      have hu : axis 0 L = axis 0 (L-m) ∪ axis (L-m) m := by
        ext z
        simp only [mem_union,axis_mem]
        omega
      have dis : Disjoint (axis 0 (L-m)) (axis (L-m) m) := by
        rw [disjoint_left]
        intro z hz hz'
        rw [axis_mem] at hz hz'
        omega
      rw [← ink_count, hu, sum_union dis, ink_count, ink_count,
        one_hit _ _ _ hi, ih (L-m) hp, hd, hm']
      omega

theorem remainder_lt {i : ℕ} (hi : i<m) (L : ℕ) :
    (L:ℤ)-m*(res m i (axis 0 L)).card < m := by
  have h := Nat.mod_lt L (show 0 < m by omega)
  have e : (m:ℤ)*(L/m : ℕ) + (L%m : ℕ) = L := by exact_mod_cast Nat.div_add_mod L m
  rw [residue_count hi, mul_add]
  split <;> simp only [mul_one, mul_zero] <;> omega

def stripe (m i l z : ℕ) : ℤ := ink m i z - ink m l z

theorem stripe_one {i l L : ℕ} (hi : i < L%m) (hl : L%m ≤ l) (hlm : l<m) :
    ∑ z ∈ axis 0 L, stripe m i l z = 1 := by
  simp only [stripe, sum_sub_distrib, ink_count, residue_count hlm,
    residue_count (show i<m by omega), if_pos hi, if_neg (not_lt.mpr hl)]
  omega

theorem stripe_zero {i l : ℕ} (hi : i<m) (hl : l<m) (x : ℕ) :
    ∑ z ∈ axis x m, stripe m i l z = 0 := by
  simp only [stripe, sum_sub_distrib, ink_count, one_hit x m i hi,
    one_hit x m l hl, sub_self]

def weight (m i j l k : ℕ) (z : ℕ × ℕ) : ℤ :=
  stripe m i l z.1 * stripe m j k z.2

theorem weight_sum (m i j l k : ℕ) (q : Box) :
    ∑ z ∈ q.cells, weight m i j l k z =
    (∑ x ∈ q.xs, stripe m i l x) * (∑ y ∈ q.ys, stripe m j k y) := by
  unfold Box.cells
  rw [sum_product]
  simp only [weight, ← mul_sum, ← sum_mul]

def shadow (m : ℕ) (S : Finset (ℕ × ℕ)) :=
  S.image (fun z => (z.1%m,z.2%m))

theorem Good.either_point (g : Good Z W H a b) (hm : m=a ∨ m=b)
    {i j l k : ℕ} (hi : i<W%m) (hj : j<H%m)
    (hl : W%m ≤ l) (hlm : l<m) (hk : H%m ≤ k) (hkm : k<m) :
    (i,j) ∈ shadow m (missing Z W H) ∨ (l,k) ∈ shadow m (missing Z W H) := by
  have hc : ∑ z ∈ cover Z, weight m i j l k z = 0 := by
    unfold cover
    rw [sum_biUnion (by intro i _ j _ h; exact g.sep i j h)]
    refine sum_eq_zero fun u _ => ?_
    rw [weight_sum]
    have ho : (Z u).w=m ∨ (Z u).h=m := by have := g.dir u; omega
    rcases ho with e|e
    · rw [Box.xs, e, stripe_zero (show i<m by omega) hlm, zero_mul]
    · rw [Box.ys, e, stripe_zero (show j<m by omega) hkm, mul_zero]
  have hb : ∑ z ∈ (board W H).cells, weight m i j l k z = 1 := by
    rw [weight_sum,Box.xs,Box.ys]
    simp only [board, stripe_one hi hl hlm, stripe_one hj hk hkm, one_mul]
  have hv := sum_sdiff g.sub (f := weight m i j l k)
  rw [hc,add_zero,hb] at hv
  by_contra h
  have hn : ∑ z ∈ missing Z W H, weight m i j l k z ≤ 0 := by
    refine sum_nonpos fun z hz => ?_
    have hn₁ : ¬(z.1%m=i ∧ z.2%m=j) :=
      fun e => h (.inl (mem_image.mpr ⟨z,hz,Prod.ext e.1 e.2⟩))
    have hn₂ : ¬(z.1%m=l ∧ z.2%m=k) :=
      fun e => h (.inr (mem_image.mpr ⟨z,hz,Prod.ext e.1 e.2⟩))
    unfold weight stripe ink
    split_ifs <;> omega
  exact absurd (hv ▸ hn : (1:ℤ)≤0) (by decide)

def upperBlock (W H m : ℕ) := axis 0 (W%m) ×ˢ axis 0 (H%m)
def lowerBlock (W H m : ℕ) := axis (W%m) (m-W%m) ×ˢ axis (H%m) (m-H%m)

/-- One whole product of classes is present, including in a tie. -/
theorem Good.blocks (g : Good Z W H a b) (hm : m=a ∨ m=b) (mp : 0<m) :
    upperBlock W H m ⊆ shadow m (missing Z W H) ∨
    lowerBlock W H m ⊆ shadow m (missing Z W H) := by
  by_cases hit : upperBlock W H m ⊆ shadow m (missing Z W H)
  · exact .inl hit
  right
  obtain ⟨⟨i,j⟩,hp,hp'⟩ := not_subset.mp hit
  rintro ⟨l,k⟩ hz
  simp only [upperBlock, lowerBlock,mem_product,axis_mem] at hp hz
  have := Nat.mod_lt W mp
  have := Nat.mod_lt H mp
  exact (g.either_point hm (i:=i) (j:=j) (l:=l) (k:=k)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).resolve_left hp'

theorem Good.bar_le (g : Good Z W H a b) (hm : m=a ∨ m=b) (mp : 0<m) :
    bar W H m ≤ (missing Z W H).card := by
  have aux : (shadow m (missing Z W H)).card ≤ (missing Z W H).card := card_image_le
  rcases g.blocks hm mp with h|h
  · have hc := (card_le_card h).trans aux
    rw [upperBlock, card_product, axis_card, axis_card] at hc
    exact le_trans (min_le_left _ _) hc
  · have hc := (card_le_card h).trans aux
    rw [lowerBlock, card_product, axis_card, axis_card] at hc
    exact le_trans (min_le_right _ _) hc

/-- A bound independent of the number of filling sums. -/
theorem bar_lower (p : RealPacks W H a b n) (area : W*H=n*(a*b)+K)
    (hm : m=a ∨ m=b) (mp : 0<m) : bar W H m ≤ K := by
  obtain ⟨Z,g⟩ := integer_boxes p
  rw [← g.waste area]
  exact g.bar_le hm mp

def Clean (m : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  (∃ i<m, Misses Prod.fst S m i) ∧ (∃ j<m, Misses Prod.snd S m j)

theorem Good.tight (g : Good Z W H a b) (hm : m=a ∨ m=b) (mp : 0<m)
    (pos : 0<(missing Z W H).card) (eq : (missing Z W H).card=bar W H m) :
    Clean m (missing Z W H) := by
  have hw := Nat.mod_lt W mp
  have hh := Nat.mod_lt H mp
  have aux : (shadow m (missing Z W H)).card ≤ bar W H m :=
    le_trans card_image_le eq.le
  have inside (z : ℕ × ℕ) (hz : z ∈ missing Z W H) :
      (z.1%m,z.2%m) ∈ shadow m (missing Z W H) := mem_image.mpr ⟨z,hz,rfl⟩
  rcases g.blocks hm mp with sub|sub
  · have he : upperBlock W H m = shadow m (missing Z W H) := by
      apply eq_of_subset_of_card_le sub
      rw [upperBlock, card_product, axis_card, axis_card]
      exact aux.trans (min_le_left _ _)
    refine ⟨⟨W%m,hw,?_⟩,⟨H%m,hh,?_⟩⟩ <;> intro z hz <;>
      have hx := inside z hz <;>
      rw [← he, upperBlock, mem_product, axis_mem, axis_mem] at hx <;> omega
  · have he : lowerBlock W H m = shadow m (missing Z W H) := by
      apply eq_of_subset_of_card_le sub
      rw [lowerBlock, card_product, axis_card, axis_card]
      exact aux.trans (min_le_right _ _)
    have hpos : 0<W%m*(H%m) := lt_of_lt_of_le pos (eq.le.trans (min_le_left _ _))
    have hW : W%m ≠ 0 := by intro h; rw [h,zero_mul] at hpos; omega
    have hH : H%m ≠ 0 := by intro h; rw [h,mul_zero] at hpos; omega
    refine ⟨⟨0,mp,?_⟩,⟨0,mp,?_⟩⟩ <;> intro z hz <;>
      have hx := inside z hz <;>
      rw [← he, lowerBlock, mem_product, axis_mem, axis_mem] at hx <;> omega

#print axioms bar_lower
#print axioms Good.tight

end PalletLoading.Lines
