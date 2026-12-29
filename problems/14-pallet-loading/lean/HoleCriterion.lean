import HoleArrays
import HoleCoprime
import HoleWheel
import HoleSearch

/-! A prescribed unit vacancy has a fractional exact cover precisely
when it has an integral tiling, and eight grids suffice. For a positive
target with one spare unit of area, the four-candidate search decides
the original real-placement problem. -/
namespace PalletLoading.Hole
open Lines Grids Finset

variable {a b W H n x y t : ℕ}

theorem eight (ha : 1<a) (hb : 1<b) (hx : x<W) (hy : y<H) :
    Fractional a b (mask W H x y) ↔ Mosaic W H a b x y 8 := by
  refine ⟨fun f => ?_,fun g => g.integral.fractional⟩
  by_cases size : 1<W*H
  · exact (necessary ha hb hx hy size f).mosaic ha hb (f.coprime ha hb hx hy size)
  have w := Nat.le_mul_of_pos_right W (show 0<H by omega)
  have h := Nat.le_mul_of_pos_left H (show 0<W by omega)
  rw [show W=1 by omega,show H=1 by omega,show x=0 by omega,show y=0 by omega]
  exact empty _ _

theorem lifting (ha : 1<a) (hb : 1<b) (hx : x<W) (hy : y<H) :
    Fractional a b (mask W H x y) ↔ Integral a b (mask W H x y) :=
  ⟨fun f => ((eight ha hb hx hy).mp f).integral,Integral.fractional⟩

theorem prescribed (ha : 1<a) (hb : 1<b) (hx : x<W) (hy : y<H) :
    Integral a b (mask W H x y) ↔ (W=1 ∧ H=1) ∨ a.Coprime b ∧ Position W H a b x y := by
  constructor
  · intro i
    by_cases size : 1<W*H
    · exact Or.inr ⟨i.fractional.coprime ha hb hx hy size,necessary ha hb hx hy size i.fractional⟩
    have w := Nat.le_mul_of_pos_right W (show 0<H by omega)
    have h := Nat.le_mul_of_pos_left H (show 0<W by omega)
    exact Or.inl ⟨by omega,by omega⟩
  · rintro (⟨rfl,rfl⟩|⟨cop,p⟩)
    · rw [show x=0 by omega,show y=0 by omega]
      exact (empty _ _).integral
    · exact (p.mosaic ha hb cop).integral

theorem witness (ha : 1<a) (hb : 1<b) (area : W*H=n*(a*b)+1)
    (h : site W H a b=some t) :
    Mosaic W H a b t t 8 ∧ Cert W H a b 8 (n*(a*b)) := by
  obtain ⟨cop,p⟩ := site_sound h
  have g := p.mosaic ha hb cop
  obtain ⟨_,r,_,u,_⟩ := p
  exact ⟨g,g.cert (by omega) (by omega) area⟩

theorem found_site (ha : 1<a) (hb : 1<b) (hn : 0<n)
    (area : W*H=n*(a*b)+1) (fit : RealPacks W H a b n) :
    ∃ t, site W H a b=some t := by
  have pos := Nat.mul_pos hn (Nat.mul_pos (show 0<a by omega) (show 0<b by omega))
  obtain ⟨x,y,hx,hy,i⟩ := from_packing fit area
  have cop := i.fractional.coprime ha hb hx hy (by omega)
  exact site_complete ha hb cop (necessary ha hb hx hy (by omega) i.fractional)

theorem free (ha : 1<a) (hb : 1<b) (hn : 0<n) (area : W*H=n*(a*b)+1) :
    RealPacks W H a b n ↔ (site W H a b).isSome=true := by
  constructor
  · intro fit
    obtain ⟨t,e⟩ := found_site ha hb hn area fit
    rw [e]
    rfl
  · intro h
    cases e : site W H a b with
    | none => rw [e] at h; contradiction
    | some t => exact (witness ha hb area e).2.sound (by omega) (by omega)

theorem square : RealPacks 25 25 3 4 52 := by
  have p : Position 25 25 3 4 12 12 := by decide
  have g := p.mosaic (by decide) (by decide) (by decide)
  exact (g.cert (n:=52) (by decide) (by decide) (by decide)).sound (by decide) (by decide)

theorem smaller : ¬ RealPacks 13 13 3 4 14 := by
  intro h
  obtain ⟨x,y,hx,hy,p⟩ := from_packing h (by decide)
  obtain ⟨l,r,_,_,s,t⟩ := necessary (by decide) (by decide) hx hy (by decide) p.fractional
  have u : 3∣x := Nat.dvd_of_mod_eq_zero (by unfold Sign at s; omega)
  have v : 4∣x := Nat.dvd_of_mod_eq_zero (by unfold Sign at t; omega)
  have high := Nat.le_of_dvd l ((by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd u v)
  omega

example : ∃ t, site 7 7 2 3=some t :=
  site_complete (by decide) (by decide) (by decide) (by decide : Position 7 7 2 3 3 3)

example : ∃ t, site 29 29 3 5=some t :=
  site_complete (by decide) (by decide) (by decide) (by decide : Position 29 29 3 5 14 14)

#print axioms square
#print axioms smaller
#print axioms eight
#print axioms lifting
#print axioms prescribed
#print axioms witness
#print axioms free
end PalletLoading.Hole
