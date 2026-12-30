import HoleAudit

/- Checks the types used by the one-vacancy article and exercises the pictured
examples. The placement proofs themselves belong to the imported package. -/

namespace ArticleAudit
open PalletLoading PalletLoading.Hole PalletLoading.Grids PalletLoading.Lines

variable {W H a b x y n : ℕ}

def Equations (W H a b x y : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P : I → Box) (w : I → ℝ),
    (∀ i, ((P i).w=a ∧ (P i).h=b) ∨ ((P i).w=b ∧ (P i).h=a)) ∧
    (∀ i, (P i).x+(P i).w≤W ∧ (P i).y+(P i).h≤H) ∧
    (∀ i, 0≤w i) ∧
    (∀ z∈(board W H).cells, (∑ i, if z∈(P i).cells then w i else 0) =
      if z=(x,y) then 0 else 1)

theorem fixed_cell (ha : 0<a) (hb : 0<b) (hx : x<W) (hy : y<H) :
    (Equations W H a b x y ↔ Integral a b (mask W H x y)) ∧
    (Equations W H a b x y ↔ Mosaic W H a b x y 8) ∧
    (Equations W H a b x y ↔ Legal W H a b x y) := by
  obtain ⟨tiles,grids,test⟩ := exact_mask ha hb hx hy
  exact ⟨tiles,grids,test.trans fixed_eq⟩

theorem real_cell (ha : 0<a) (hb : 0<b) (hx : x<W) (hy : y<H)
    (area : W*H=n*(a*b)+1) :
    Equations W H a b x y ↔
    ∃ w h : Fin n → ℕ, (∀ i, (w i=a ∧ h i=b) ∨ (w i=b ∧ h i=a)) ∧
    ∃ r s : Fin n → ℝ,
      (∀ i, 0≤r i ∧ 0≤s i ∧ r i+w i≤W ∧ s i+h i≤H) ∧
      (∀ i j, i≠j → r i+w i≤r j ∨ r j+w j≤r i ∨ s i+h i≤s j ∨ s j+h j≤s i) ∧
      (∀ i, r i+w i≤x ∨ ((x+1:ℕ):ℝ)≤r i ∨ s i+h i≤y ∨ ((y+1:ℕ):ℝ)≤s i) :=
  weighted_real ha hb hx hy area

theorem unmarked (ha : 0<a) (hb : 0<b) (hn : 0<n)
    (area : W*H=n*(a*b)+1) :
    RealPacks W H a b n ↔
    ∃ t, t<W ∧ t<H ∧ Equations W H a b t t ∧ Mosaic W H a b t t 8 := by
  rw [diagonal ha hb hn area]
  constructor
  · rintro ⟨t,hx,hy,fit⟩
    have win := (weighted_real ha hb hx hy area).mpr fit
    exact ⟨t,hx,hy,win,(exact_mask ha hb hx hy).2.1.mp win⟩
  · rintro ⟨t,hx,hy,h,_⟩
    exact ⟨t,hx,hy,(weighted_real ha hb hx hy area).mp h⟩

theorem normalized (A B u v n : ℕ) (hu : 0<u) (hv : 0<v) (hn : 0<n)
    (area : let g := u.gcd v
            (A/g)*(B/g)=n*((u/g)*(v/g))+1) :
    (RealPacks A B u v n ↔ single A B u v n=true) ∧
    (RealPacks A B u v n ↔ Cert A B u v 8 (n*(u*v))) := original A B u v n hu hv hn area

#guard fixed 4 4 1 3 0 0
#guard fixed 4 4 3 1 0 0
#guard fixed 7 7 2 3 3 3
#guard !(fixed 7 7 2 3 0 0)
#guard !(fixed 7 7 2 3 2 2)
#guard !(fixed 9 9 2 4 4 4)
#guard fixed 1 1 2 4 0 0
#guard fixed 11 11 2 3 5 5
#guard fixed 11 11 2 3 2 2
#guard locate 11 11 2 3 == some 2
#guard locate 7 7 2 3 == some 3
#guard locate 1 10 1 3 == some 0
#guard locate 13 13 3 4 == none
#guard single 23 22 4 6 20
#guard !(single 26 27 6 8 14)
#guard !(single 8 8 2 2 16)
#guard single 1 10 1 3 3
#guard fixed 2 4 1 1 1 2

#print axioms fixed_cell
#print axioms real_cell
#print axioms unmarked
#print axioms normalized
end ArticleAudit
