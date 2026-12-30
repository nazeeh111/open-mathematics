import HoleDivision

/-! Subdivide each of the bounded number of grids without losing
the position of the missing cell. -/
namespace PalletLoading.Hole
open Lines Grids Finset

variable {a b k W H x y : ℕ}

private theorem line {i j : ℕ} (x a : ℕ) (h : i<j) :
    x+i*a+a≤x+j*a := by
  have e := Nat.mul_le_mul_right a h
  rw [Nat.succ_mul] at e
  omega

theorem grid (p : Box) (align : Aligned a b p) : Integral a b p.cells := by
  have dims : ∃ u v C R : ℕ, ((u=a ∧ v=b) ∨ (u=b ∧ v=a)) ∧ p.w=C*u ∧ p.h=R*v := by
    rcases align with ⟨⟨i,h⟩,⟨j,g⟩⟩|⟨⟨i,h⟩,⟨j,g⟩⟩
    · exact ⟨a,b,i,j,Or.inl ⟨rfl,rfl⟩,h.trans (mul_comm _ _),g.trans (mul_comm _ _)⟩
    · exact ⟨b,a,i,j,Or.inr ⟨rfl,rfl⟩,h.trans (mul_comm _ _),g.trans (mul_comm _ _)⟩
  obtain ⟨u,v,C,R,shape,xw,yh⟩ := dims
  let I := Fin C × Fin R
  let q (i : I) : Box := ⟨p.x+i.1.val*u,p.y+i.2.val*v,u,v⟩
  refine ⟨I,inferInstance,q,fun _ => shape,?_,?_,?_⟩
  · intro i z hz
    have ex := line p.x u i.1.isLt
    have ey := line p.y v i.2.isLt
    simp only [Box.cells,Box.xs,Box.ys,mem_product,axis_mem,q] at hz ⊢
    omega
  · rintro ⟨i,j⟩ ⟨l,s⟩ ne
    apply Division.apart
    unfold Apart
    dsimp only [q]
    rcases lt_trichotomy i.val l.val with h|h|h
    · exact Or.inl (line _ _ h)
    · have il := Fin.ext h
      rcases lt_trichotomy j.val s.val with e|e|e
      · exact Or.inr (Or.inr (Or.inl (line _ _ e)))
      · exact (ne (Prod.ext il (Fin.ext e))).elim
      · exact Or.inr (Or.inr (Or.inr (line _ _ e)))
    · exact Or.inr (Or.inl (line _ _ h))
  · simp only [Box.size,xw,yh,I,q,sum_const,card_univ,Fintype.card_prod,
      Fintype.card_fin,smul_eq_mul]
    exact le_of_eq (by ring)

theorem Mosaic.integral (g : Mosaic W H a b x y k) : Integral a b (mask W H x y) := by
  classical
  obtain ⟨I,t,P,_,_,dir,_,d⟩ := g
  have split (i : I) : ∃ (J : Type) (_ : Fintype J) (Q : J → Box),
      (∀ j, Waste.Word.Shape a b (Q j)) ∧ Division (P i).cells Q :=
    grid _ (dir i)
  choose J inst Q shape parts using split
  letI (i : I) : Fintype (J i) := inst i
  exact ⟨Σ i, J i,inferInstance,fun u => Q u.1 u.2,fun u => shape u.1 u.2,d.refine parts⟩

theorem empty (a b : ℕ) : Mosaic 1 1 a b 0 0 8 := by
  let P (i : Fin 0) : Box := Fin.elim0 i
  refine ⟨Fin 0,inferInstance,P,by simp,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
  rw [mask_size (by decide) (by decide)]
  exact Nat.zero_le _

#print axioms grid
#print axioms Mosaic.integral
end PalletLoading.Hole
