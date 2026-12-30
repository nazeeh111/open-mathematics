import HoleCharge

/-! Finite partitions into boxes. Counting all cells converts a
disjoint placement with adequate area into an exact integral cover. -/

namespace PalletLoading.Hole
open Lines Grids Finset

variable {a b W H x y n k : ℕ} {I : Type} [Fintype I] {P : I → Box}
  {S : Finset Cell} {z : Cell}

structure Division (S : Finset Cell) (P : I → Box) : Prop where
  inside : ∀ i, (P i).cells⊆S
  sep : ∀ i j, i≠j → Disjoint (P i).cells (P j).cells
  count : S.card≤∑ i, (P i).w*(P i).h

def Integral (a b : ℕ) (S : Finset Cell) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P : I → Box), (∀ i, Waste.Word.Shape a b (P i)) ∧ Division S P

def Mosaic (W H a b x y k : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P : I → Box), Fintype.card I≤k ∧
    (∀ i, Within W H (P i)) ∧ (∀ i, Aligned a b (P i)) ∧
    (∀ i j, i≠j → Apart (P i) (P j)) ∧ Division (mask W H x y) P

theorem Division.covered (d : Division S P) : univ.biUnion (fun i => (P i).cells)=S := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp hz
    exact d.inside _ hit
  rw [card_biUnion (by intro i _ j _ ne; exact d.sep _ _ ne)]
  simpa only [Box.size] using d.count

theorem Integral.fractional (h : Integral a b S) : Fractional a b S := by
  obtain ⟨I,t,P,shape,d⟩ := h
  refine ⟨I,t,P,fun _ => 1,shape,d.inside,fun _ => zero_le_one,?_⟩
  intro z hz
  rw [← d.covered] at hz
  obtain ⟨i,_,hit⟩ := mem_biUnion.mp hz
  unfold load
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [if_pos hit]
  · intro j _ ne
    exact if_neg (fun hj => disjoint_left.mp (d.sep _ _ ne) hj hit)

theorem Division.refine (d : Division S P)
    {J : I → Type} [∀ i, Fintype (J i)] {F : ∀ i, J i → Box}
    (parts : ∀ i, Division (P i).cells (F i)) :
    Division S (fun u : Σ i, J i => F u.1 u.2) := by
  refine ⟨fun u => ((parts _).inside _).trans (d.inside _),?_,?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ ne
    by_cases eq : i=k
    · subst k
      exact (parts i).sep j l (fun e => ne (by rw [e]))
    exact Disjoint.mono ((parts i).inside j) ((parts k).inside l) (d.sep _ _ eq)
  · rw [Fintype.sum_sigma]
    refine d.count.trans (sum_le_sum fun i _ => ?_)
    simpa only [Box.size] using (parts i).count

theorem Division.apart {p q : Box} (sep : Apart p q) : Disjoint p.cells q.cells := by
  rw [disjoint_left]
  intro z u v
  simp only [Box.cells,mem_product,Box.xs,Box.ys,axis_mem] at u v
  unfold Apart at sep
  omega

theorem Mosaic.cert (h : Mosaic W H a b x y k) (hx : x<W) (hy : y<H)
    (area : W*H=n*(a*b)+1) : Cert W H a b k (n*(a*b)) := by
  obtain ⟨I,t,P,num,loc,dir,sep,d⟩ := h
  refine ⟨I,t,P,num,dir,loc,sep,?_⟩
  have c := d.count
  rw [mask_size hx hy,area,Nat.add_sub_cancel] at c
  exact c

theorem from_packing (fit : RealPacks W H a b n) (area : W*H=n*(a*b)+1) :
    ∃ x y, x<W ∧ y<H ∧ Integral a b (mask W H x y) := by
  obtain ⟨Z,good⟩ := integer_boxes fit
  obtain ⟨⟨x,y⟩,one⟩ := card_eq_one.mp (good.waste area)
  have hit : (x,y)∈missing Z W H := by rw [one,mem_singleton]
  obtain ⟨inside,outside⟩ := mem_sdiff.mp hit
  simp only [board,Box.cells,Box.xs,Box.ys,mem_product,axis_mem,zero_add] at inside
  refine ⟨x,y,inside.1.2,inside.2.2,Fin n,inferInstance,Z,good.dir,?_,good.sep,?_⟩
  · intro i z hz
    have cell : z∈cover Z := mem_biUnion.mpr ⟨i,mem_univ _,hz⟩
    exact mem_erase.mpr ⟨fun eq => outside (eq ▸ cell),good.sub cell⟩
  · have vol (i) : (Z i).w*(Z i).h=a*b := by
      rcases good.dir i with ⟨u,v⟩|⟨u,v⟩ <;> simp [u,v,Nat.mul_comm]
    rw [mask_size inside.1.2 inside.2.2,area,Nat.add_sub_cancel]
    simp only [vol,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,le_refl]

#print axioms Integral.fractional
#print axioms Division.refine
#print axioms Mosaic.cert
#print axioms from_packing
end PalletLoading.Hole
