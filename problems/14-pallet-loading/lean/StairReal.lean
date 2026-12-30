import FifteenGrid

/-! A description by n rectangular grids with arbitrary real origins.
Only the bounding rectangles have to be pairwise separated. Empty
arrays are harmless and may be used as padding. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open AxisChange Finset Progression Fifteen

def RealGrids (W H a b k l n : ℕ) : Prop :=
  ∃ (o : Fin n → Bool) (c r : Fin n → ℕ),
    (∑ i, if o i=false then c i*r i else 0)=k ∧
    (∑ i, if o i=true then c i*r i else 0)=l ∧
    ∃ x y, Fits (fun t : ℤ => (t:ℝ)) (fun z t => z+(t:ℝ)) W H
      (fun i => ((c i*size a b (o i):ℕ):ℤ))
      (fun i => ((r i*size b a (o i):ℕ):ℤ)) x y

def Minimum (W H a b k l m : ℕ) : Prop :=
  RealGrids W H a b k l m ∧ ∀ n, RealGrids W H a b k l n → m≤n

variable {W H a b k l n : ℕ}

theorem grids_iff :
    RealGrids W H a b k l n ↔ ∃ G : Fin n → Block, Layout W H a b k l G := by
  unfold RealGrids
  constructor
  · rintro ⟨o,c,r,hor,ver,plan⟩
    let w (i) := c i*size a b (o i)
    let h (i) := r i*size b a (o i)
    obtain ⟨x,y,inside,apart⟩ := (real_packing_iff_integer _ _ _ _).mp plan
    let G (i) : Block := ⟨(x i).toNat,(y i).toNat,o i,c i,r i⟩
    refine ⟨G,hor,ver,?_,?_⟩
    · intro i
      have e := inside i
      change 0≤x i ∧ 0≤y i ∧ x i+w i≤(W:ℤ) ∧ y i+h i≤(H:ℤ) at e
      change (x i).toNat+w i≤W ∧ (y i).toNat+h i≤H
      omega
    · intro i j ne
      have u := inside i
      have v := inside j
      have e := apart i j ne
      change 0≤x i ∧ 0≤y i ∧ x i+w i≤(W:ℤ) ∧ y i+h i≤(H:ℤ) at u
      change 0≤x j ∧ 0≤y j ∧ x j+w j≤(W:ℤ) ∧ y j+h j≤(H:ℤ) at v
      change x i+w i≤x j ∨ x j+w j≤x i ∨ y i+h i≤y j ∨ y j+h j≤y i at e
      change (x i).toNat+w i≤(x j).toNat ∨ (x j).toNat+w j≤(x i).toNat ∨
        (y i).toNat+h i≤(y j).toNat ∨ (y j).toNat+h j≤(y i).toNat
      omega
  · rintro ⟨G,p⟩
    refine ⟨fun i => (G i).turned,fun i => (G i).cols,fun i => (G i).rows,p.h,p.v,?_⟩
    let w (i) := (G i).cols*size a b (G i).turned
    let h (i) := (G i).rows*size b a (G i).turned
    apply (real_packing_iff_integer _ _ _ _).mpr
    refine ⟨fun i => ((G i).x:ℤ),fun i => ((G i).y:ℤ),?_,?_⟩
    · intro i
      have e := p.inside i
      change (G i).x+w i≤W ∧ (G i).y+h i≤H at e
      change 0≤((G i).x:ℤ) ∧ 0≤((G i).y:ℤ) ∧ ((G i).x:ℤ)+w i≤W ∧ ((G i).y:ℤ)+h i≤H
      omega
    · intro i j ne
      have e := p.apart i j ne
      change (G i).x+w i≤(G j).x ∨ (G j).x+w j≤(G i).x ∨
        (G i).y+h i≤(G j).y ∨ (G j).y+h j≤(G i).y at e
      change ((G i).x:ℤ)+w i≤(G j).x ∨ ((G j).x:ℤ)+w j≤(G i).x ∨
        ((G i).y:ℤ)+h i≤(G j).y ∨ ((G j).y:ℤ)+h j≤(G i).y
      omega

theorem RealGrids.sound (g : RealGrids W H a b k l n) : RealSplit W H a b k l := by
  obtain ⟨_,p⟩ := grids_iff.mp g
  exact p.sound

#print axioms grids_iff
#print axioms RealGrids.sound
end PalletLoading.Support.Sampling.Profile.Stairs
