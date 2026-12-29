import HoleInterior
import HoleDivision
import HoleArms
import Mathlib.Algebra.BigOperators.Fin

/-! Assemble four disjoint tiled rectangles around the given hole,
keeping its coordinates and the upper bound of eight array regions. -/

namespace PalletLoading.Hole
open Lines Grids Finset

variable {a b W H x y : ℕ}

private def shift (s t : Box) : Box := ⟨s.x+t.x,s.y+t.y,t.w,t.h⟩

private def Sub (p r : Box) :=
  p.x≤r.x ∧ r.x+r.w≤p.x+p.w ∧ p.y≤r.y ∧ r.y+r.h≤p.y+p.h

private theorem separated {p q u v : Box} (sep : Apart p q) (l : Sub p u) (r : Sub q v) :
    Apart u v := by unfold Apart at sep ⊢; unfold Sub at l r; omega

private theorem assemble (L : List Box) (size : L.length=4)
    (hx : x<W) (hy : y<H)
    (ok : ∀ p∈L, Within W H p)
    (avoid : ∀ p∈L, (x,y)∉p.cells)
    (sep : L.Pairwise Apart)
    (area : W*H=(L.map (fun p => p.w*p.h)).sum+1)
    (build : ∀ p∈L, Cert p.w p.h a b 2 (p.w*p.h)) :
    Mosaic W H a b x y 8 := by
  classical
  let T (i : Fin L.length) := L.get i
  have part (i : Fin L.length) : ∃ (I : Type) (_ : Fintype I) (P : I → Box),
      Fintype.card I≤2 ∧ (∀ j, Aligned a b (P j)) ∧
      (∀ j, Within (T i).w (T i).h (P j)) ∧
      (∀ j k, j≠k → Apart (P j) (P k)) ∧
      (T i).w*(T i).h≤∑ j, (P j).w*(P j).h :=
    build _ (L.get_mem i)
  choose I inst P card dir room diff total using part
  letI (i : Fin L.length) : Fintype (I i) := inst i
  let J := Σ i, I i
  let Q (u : J) := shift (T u.1) (P u.1 u.2)
  have count : Fintype.card J≤8 := by
    unfold J
    rw [Fintype.card_sigma]
    apply (sum_le_sum (s:=univ) (fun i _ => card i)).trans
    simp [size]
  have inside (u : J) : Sub (T u.1) (Q u) := by
    have h := room u.1 u.2
    simp only [Sub,Q,shift,Within] at h ⊢
    omega
  have fit (u : J) : Within W H (Q u) := by
    have h := ok _ (L.get_mem u.1)
    have t := inside u
    change Within W H (T u.1) at h
    unfold Within at h ⊢
    unfold Sub at t
    omega
  have apart (u v : J) (ne : u≠v) : Apart (Q u) (Q v) := by
    obtain ⟨i,j⟩ := u
    obtain ⟨k,l⟩ := v
    rcases lt_trichotomy i k with h|h|h
    · exact separated (List.pairwise_iff_get.mp sep _ _ h) (inside ⟨i,j⟩) (inside ⟨k,l⟩)
    · subst k
      have e := diff i j l (fun eq => ne (by rw [eq]))
      simp only [Q,shift,Apart] at e ⊢
      omega
    · have e := separated (List.pairwise_iff_get.mp sep _ _ h) (inside ⟨k,l⟩) (inside ⟨i,j⟩)
      unfold Apart at e ⊢
      omega
  refine ⟨J,inferInstance,Q,count,fit,fun u => dir u.1 u.2,apart,?_,
    fun i j ne => Division.apart (apart i j ne),?_⟩
  · intro u z hz
    have bounds := fit u
    have loc := inside u
    unfold Within at bounds
    unfold Sub at loc
    have hit : z∈(T u.1).cells := by
      simp only [Box.cells,Box.xs,Box.ys,mem_product,axis_mem] at hz ⊢
      omega
    refine mem_erase.mpr ⟨fun e => avoid _ (L.get_mem u.1) (e ▸ hit),?_⟩
    simp only [board,Box.cells,Box.xs,Box.ys,mem_product,axis_mem] at hz ⊢
    omega
  · have sum := sum_le_sum (s:=univ) (fun i _ => total i)
    have eq : (∑ i, (T i).w*(T i).h)=(L.map (fun p => p.w*p.h)).sum :=
      Fin.sum_univ_fun_getElem L (fun p => p.w*p.h)
    rw [mask_size hx hy,area,Nat.add_sub_cancel,← eq]
    simp only [J,Q,shift,Fintype.sum_sigma]
    exact sum

theorem wheel {R U : ℕ} (w : W=x+1+R) (z : H=y+1+U)
    (first : Cert (x+1) y a b 2 ((x+1)*y))
    (second : Cert R (y+1) a b 2 (R*(y+1)))
    (third : Cert (R+1) U a b 2 ((R+1)*U))
    (fourth : Cert x (U+1) a b 2 (x*(U+1))) : Mosaic W H a b x y 8 := by
  let L : List Box := [⟨0,0,x+1,y⟩,⟨x+1,0,R,y+1⟩,⟨x,y+1,R+1,U⟩,⟨0,y,x,U+1⟩]
  refine assemble L rfl (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
  · simp [L,Within]
    omega
  · simp [L,Box.cells,Box.xs,Box.ys,axis_mem]
  · simp [L,List.pairwise_cons,Apart]
  · rw [w,z]
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · intro p mem
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact first
    · exact second
    · exact third
    · exact fourth

theorem Position.mosaic (ha : 1<a) (hb : 1<b) (cop : a.Coprime b)
    (p : Position W H a b x y) : Mosaic W H a b x y 8 := by
  obtain ⟨l,r,d,u,h,k⟩ := p
  let R := W-x-1
  let U := H-y-1
  have w : W=x+1+R := by unfold R; omega
  have z : H=y+1+U := by unfold U; omega
  obtain ⟨p₁,p₂,p₃,p₄⟩ := h.pairs ha w z
  obtain ⟨q₁,q₂,q₃,q₄⟩ := k.pairs hb w z
  exact wheel w z (arm ha hb cop l p₁ q₁) (flipped ha hb cop d p₂ q₂)
    (arm ha hb cop (by omega) p₃ q₃) (flipped ha hb cop (by omega) p₄ q₄)

#print axioms wheel
#print axioms Position.mosaic
end PalletLoading.Hole
