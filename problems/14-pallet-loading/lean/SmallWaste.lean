import CyclicCriterion

/-! Obtain the line sums from the actual packing, so a promise of *at most*
one representation is sufficient, even if a dimension has no representation. -/
namespace PalletLoading.Lines
open Finset

def AtMostOne (a b L : ℕ) : Prop :=
  ∀ i j k l : ℕ, L=a*i+b*j → L=a*k+b*l → i=k ∧ j=l

variable {a b W H n K : ℕ}

theorem full_rep {Z : Fin n → Box} (g : Good Z W H a b) (hn : 0<n)
    (ne : a ≠ b) (area : W*H=n*(a*b)+K) (ka : K<a) (kb : K<b)
    (h : AtMostOne a b H) : ∃ i j, Unique a b H i j := by
  let t : Fin n := ⟨0,hn⟩
  have hk : K < (Z t).w := by
    have := g.dir t
    omega
  have hw : K < W := by
    have x := card_le_card (g.xL t)
    rw [Box.xs,axis_card,axis_card] at x
    exact lt_of_lt_of_le hk x
  have nohole : ∃ x ∈ axis 0 W, x ∉ (missing Z W H).image Prod.fst := by
    by_contra hh
    have hs : axis 0 W ⊆ (missing Z W H).image Prod.fst := by
      intro x hx
      by_contra he
      exact hh ⟨x,hx,he⟩
    have hc := (card_le_card hs).trans card_image_le
    rw [axis_card,g.waste area] at hc
    omega
  obtain ⟨x,hx,ho⟩ := nohole
  have hf := g.full hx (fun y _ hxy => ho (mem_image.mpr ⟨(x,y),hxy,rfl⟩))
  have he := hf.symm.trans (g.by_width ne x)
  exact ⟨_,_,he,fun i j eq => h i j _ _ eq he⟩

/-- Binary array certificates, for all positive sparse-waste inputs with
at most one filling sum in each dimension. Coordinates are real. -/
theorem small_iff (hn : 0<n) (ne : a ≠ b)
    (hH : AtMostOne a b H) (hW : AtMostOne a b W)
    (area : W*H=n*(a*b)+K) (kp : 0<K) (ka : K<a) (kb : K<b) :
    RealPacks W H a b n ↔ Pattern W H a b K ∨ Pattern W H b a K := by
  constructor
  · intro p
    obtain ⟨Z,g⟩ := integer_boxes p
    obtain ⟨_,_,uH⟩ := full_rep g hn ne area ka kb hH
    obtain ⟨_,_,uW⟩ := full_rep g.flip hn ne ((Nat.mul_comm H W).trans area) ka kb hW
    exact (cyclic_iff ne uH uW area kp ka kb).mp p
  · rintro (p|p)
    · exact p.fits (by omega) (by omega) area
    · exact flip_tiles (p.fits (by omega) (by omega) (by rw [Nat.mul_comm b a]; exact area))

/-- A concrete unrestricted YES outside the positive-small-waste hypothesis. -/
theorem three_in_five_by_four : RealPacks 5 4 2 3 3 := by
  let z := ((fun i => if i.val=0 then 0 else if i.val=1 then 0 else 3) : Fin 3 → ℤ)
  let t := ((fun i => if i.val=0 then 0 else if i.val=1 then 2 else 0) : Fin 3 → ℤ)
  let w := ((fun i => if i.val=0 then 3 else if i.val=1 then 3 else 2) : Fin 3 → ℤ)
  let h := ((fun i => if i.val=0 then 2 else if i.val=1 then 2 else 3) : Fin 3 → ℤ)
  refine ⟨w,h,?_,(real_packing_iff_integer _ _ _ _).mpr ⟨z,t,?_⟩⟩
  · unfold w h
    decide
  · unfold Fits z t w h
    decide

#print axioms small_iff

end PalletLoading.Lines
