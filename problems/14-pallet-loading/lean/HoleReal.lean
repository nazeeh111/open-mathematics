import HoleAll
import Mathlib.Algebra.Order.Floor.Semiring

/-! A real packing avoiding the interior of a prescribed integral unit
cell can be rounded while that cell stays fixed. Conversely an integral
tiling of the mask yields the required indexed real placements. -/

namespace PalletLoading.Hole
open Lines Grids Finset

variable {a b W H n x y : ℕ}

def Avoid (W H a b n x y : ℕ) : Prop :=
  ∃ w h : Fin n → ℕ, (∀ i, (w i=a ∧ h i=b) ∨ (w i=b ∧ h i=a)) ∧
  ∃ r s : Fin n → ℝ,
    (∀ i, 0≤r i ∧ 0≤s i ∧ r i+w i≤W ∧ s i+h i≤H) ∧
    (∀ i j, i≠j → r i+w i≤r j ∨ r j+w j≤r i ∨ s i+h i≤s j ∨ s j+h j≤s i) ∧
    (∀ i, r i+w i≤x ∨ ((x+1:ℕ):ℝ)≤r i ∨ s i+h i≤y ∨ ((y+1:ℕ):ℝ)≤s i)

theorem Avoid.real (p : Avoid W H a b n x y) : RealPacks W H a b n := by
  obtain ⟨w,h,d,r,s,room,sep,_⟩ := p
  refine ⟨fun i => (w i : ℤ),fun i => (h i : ℤ),?_,r,s,?_⟩
  · intro i
    have := d i
    dsimp only
    omega
  simp only [Fits,Int.cast_zero,Int.cast_natCast]
  exact ⟨room,sep⟩

private theorem rounded {r s : ℝ} {w : ℕ} (hr : 0≤r) (e : r+w≤s) :
    ⌊r⌋₊+w≤⌊s⌋₊ := by
  rw [← Nat.floor_add_natCast hr]
  exact Nat.floor_mono e

private theorem end_at {r : ℝ} {w x : ℕ} (hr : 0≤r) (e : r+w≤x) :
    ⌊r⌋₊+w≤x := by
  simpa only [Nat.floor_natCast] using rounded hr e

theorem Avoid.integral (hx : x<W) (hy : y<H) (area : W*H=n*(a*b)+1)
    (p : Avoid W H a b n x y) : Integral a b (mask W H x y) := by
  obtain ⟨w,h,d,r,s,room,sep,hole⟩ := p
  let q (i) : Box := ⟨⌊r i⌋₊,⌊s i⌋₊,w i,h i⟩
  have bounds (i) : Within W H (q i) :=
    ⟨end_at (room i).1 (room i).2.2.1,end_at (room i).2.1 (room i).2.2.2⟩
  have avoid (i) : Apart (q i) ⟨x,y,1,1⟩ := by
    rcases hole i with e|e|e|e
    · exact Or.inl (end_at (room i).1 e)
    · exact Or.inr (Or.inl (Nat.le_floor e))
    · exact Or.inr (Or.inr (Or.inl (end_at (room i).2.1 e)))
    · exact Or.inr (Or.inr (Or.inr (Nat.le_floor e)))
  refine ⟨Fin n,inferInstance,q,d,?_,?_,?_⟩
  · rintro i ⟨l,v⟩ mem
    have g := bounds i
    have t := avoid i
    simp only [Within,Apart,Box.cells,Box.xs,Box.ys,mem_product,axis_mem] at g t mem
    rw [in_mask]
    omega
  · intro i j ne
    apply Division.apart
    rcases sep i j ne with e|e|e|e
    · exact Or.inl (rounded (room i).1 e)
    · exact Or.inr (Or.inl (rounded (room j).1 e))
    · exact Or.inr (Or.inr (Or.inl (rounded (room i).2.1 e)))
    · exact Or.inr (Or.inr (Or.inr (rounded (room j).2.1 e)))
  · have cost (i) : (q i).w*(q i).h=a*b := by
      rcases d i with ⟨f,g⟩|⟨f,g⟩ <;> simp [q,f,g,Nat.mul_comm]
    rw [mask_size hx hy,area,Nat.add_sub_cancel]
    simp only [cost,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,le_refl]

theorem Integral.avoid (ha : 0<a) (hb : 0<b) (hx : x<W) (hy : y<H)
    (area : W*H=n*(a*b)+1) (h : Integral a b (mask W H x y)) : Avoid W H a b n x y := by
  classical
  obtain ⟨I,t,P,shape,d⟩ := h
  have cost (i) : (P i).w*(P i).h=a*b := by
    rcases shape i with ⟨p,q⟩|⟨p,q⟩ <;> simp [p,q,Nat.mul_comm]
  have count : n=Fintype.card I := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha hb)
    have eq := congrArg Finset.card d.covered
    rw [card_biUnion (by intro i _ j _ ne; exact d.sep _ _ ne),
      mask_size hx hy,area,Nat.add_sub_cancel] at eq
    simpa only [Box.size,cost,sum_const,card_univ,smul_eq_mul] using eq.symm
  have dims (i) : 0<(P i).w ∧ 0<(P i).h := by
    have := shape i
    unfold Waste.Word.Shape at this
    omega
  have within (i) : Within W H (P i) := by
    have pos := dims i
    have last : ((P i).x+(P i).w-1,(P i).y+(P i).h-1)∈(P i).cells := by
      simp only [Box.cells,Box.xs,Box.ys,mem_product,axis_mem]
      omega
    have := in_mask.mp (d.inside i last)
    unfold Within
    omega
  have avoid (i) : (P i).x+(P i).w≤x ∨ x+1≤(P i).x ∨
      (P i).y+(P i).h≤y ∨ y+1≤(P i).y := by
    by_contra bad
    have hit : (x,y)∈(P i).cells := by
      simp only [Box.cells,Box.xs,Box.ys,mem_product,axis_mem]
      omega
    exact (mem_erase.mp (d.inside _ hit)).1 rfl
  have apart (i j) (ne : i≠j) : Apart (P i) (P j) := by
    have l := dims i
    have r := dims j
    by_contra bad
    unfold Apart at bad
    let z := (max (P i).x (P j).x,max (P i).y (P j).y)
    have hit : z∈(P i).cells ∧ z∈(P j).cells := by
      simp only [Box.cells,Box.xs,Box.ys,mem_product,axis_mem,z]
      omega
    exact disjoint_left.mp (d.sep i j ne) hit.1 hit.2
  let e : Fin n ≃ I := Fintype.equivOfCardEq (by rw [Fintype.card_fin,count])
  refine ⟨fun i => (P (e i)).w,fun i => (P (e i)).h,fun i => shape (e i),
    fun i => (P (e i)).x,fun i => (P (e i)).y,?_,?_,?_⟩
  · intro i
    dsimp only
    refine ⟨Nat.cast_nonneg _,Nat.cast_nonneg _,?_,?_⟩
    · exact_mod_cast (within (e i)).1
    · exact_mod_cast (within (e i)).2
  · intro i j ne
    have z := apart (e i) (e j) (fun eq => ne (e.injective eq))
    unfold Apart at z
    dsimp only
    exact_mod_cast z
  · intro i
    dsimp only
    exact_mod_cast avoid (e i)

theorem real_fixed (ha : 0<a) (hb : 0<b) (hx : x<W) (hy : y<H)
    (area : W*H=n*(a*b)+1) :
    Avoid W H a b n x y ↔ Fractional a b (mask W H x y) :=
  ⟨fun p => (p.integral hx hy area).fractional,
    fun f => ((fractional_iff ha hb hx hy).mp f).avoid ha hb hx hy area⟩

theorem diagonal (ha : 0<a) (hb : 0<b) (hn : 0<n) (area : W*H=n*(a*b)+1) :
    RealPacks W H a b n ↔ ∃ t, t<W ∧ t<H ∧ Avoid W H a b n t t := by
  constructor
  · intro fit
    obtain ⟨t,h⟩ := locate_complete ha hb hn area fit
    obtain ⟨g,hx,hy⟩ := locate_sound ha hb h
    exact ⟨t,hx,hy,g.integral.avoid ha hb hx hy area⟩
  · exact fun ⟨_,_,_,f⟩ => f.real

#print axioms Avoid.real
#print axioms Avoid.integral
#print axioms Integral.avoid
#print axioms real_fixed
#print axioms diagonal
end PalletLoading.Hole
