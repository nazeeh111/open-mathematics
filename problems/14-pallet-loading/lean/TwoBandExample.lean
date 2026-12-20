import SamplePeaks
import ThreeSquares
import Normalize

/-! A two-band example where even the long-side product with one extra
multiple of the long tile length is not enough. -/
namespace PalletLoading.Peaks
open Lines Grids Samples

private theorem contradiction_45 {j n X Y : ℕ} (add : X+Y=n)
    (long : Couple (105+84*j) 45 7 12 X Y)
    (short : Couple (105+84*j) 45 12 7 Y X) : n≤55+45*j := by
  obtain ⟨p,_,a,_⟩ := long
  obtain ⟨q,_,b,_⟩ := short
  have f : Support 45 7 12 2 3 12 := by intro u v h; omega
  have g : Support 45 7 12 1 2 7 := by intro u v h; omega
  have f' : Support 45 12 7 3 2 12 := by intro u v h; omega
  have hi := a.shape true _ _ _ (by simp [mult]; omega) g
  have hi' := a.shape true _ _ _ (by simp [mult]; omega) f
  have lo := a.shape false _ _ _ (by simp [mult]; omega) f
  have aux := b.shape false _ _ _ (by simp [mult]; omega) f'
  have u := a.bound
  have v := b.bound
  have ma : (105+84*j)%7=0 := by omega
  have mb : (105+84*j)%12=9 := by omega
  simp only [ma,mb,zero_mul,size,Bool.false_eq_true,if_true,if_false] at hi hi' lo aux u v
  by_contra! too
  have ll : 28+24*j ≤ Y := by omega
  have rr : Y ≤ 31+24*j := by omega
  have four : Y=28+24*j ∨ Y=29+24*j ∨ Y=30+24*j ∨ Y=31+24*j := by omega
  rcases four with e|e|e|e <;> omega

private def corners : List Box :=
  [⟨0,0,56,24⟩,⟨57,0,48,21⟩,⟨63,21,42,24⟩,⟨0,24,60,21⟩]

private theorem lower (j : ℕ) : RealPacks (105+84*j) 45 7 12 (55+45*j) := by
  have a : ∀ p ∈ corners, Aligned 7 12 p := by simp [corners,Aligned]
  have b : ∀ p ∈ corners, Within 105 45 p := by simp [corners,Within]
  have c : corners.Pairwise Apart := by simp [corners,List.pairwise_cons,Apart]
  have t : Cert 105 45 7 12 4 (55*84) := list_cert _ a b c
  let l : Box := ⟨0,0,84*j,21⟩
  let h : Box := ⟨0,0,84*j,24⟩
  have r₁ : Aligned 7 12 l := Or.inr ⟨dvd_mul_of_dvd_left (by decide) _,show 7 ∣ 21 by decide⟩
  have r₂ : Aligned 7 12 h := Or.inl ⟨dvd_mul_of_dvd_left (by decide) _,show 12 ∣ 24 by decide⟩
  have s₁ : Within (84*j) 21 l := by simp [l,Within]
  have s₂ : Within (84*j) 24 h := by simp [h,Within]
  have d := t.next ((one l r₁ s₁).above (one h r₂ s₂))
  have eq : 55*84+(l.w*l.h+h.w*h.h)=(55+45*j)*(7*12) := by
    dsimp [h,l]
    omega
  rw [eq] at d
  exact d.sound (by decide) (by decide)

theorem forty_five (j n : ℕ) : RealPacks (105+84*j) 45 7 12 n ↔ n≤55+45*j := by
  refine ⟨fun pack => ?_,fun h => restrict (lower j) h⟩
  obtain ⟨_,_,add,long,short⟩ := both pack (by decide) (by decide)
  exact contradiction_45 add long short

theorem original (A B a b n j g : ℕ) (hg : 0<g) (da : g ∣ a) (db : g ∣ b)
    (w : A/g=105+84*j) (h : B/g=45) (x : a/g=7) (y : b/g=12) :
    RealPacks A B a b n ↔ n≤55+45*j := by
  rw [normalize_factor hg da db,w,h,x,y]
  exact forty_five j n

example : ¬RealPacks 105 45 7 12 56 :=
  fun h => absurd ((forty_five 0 56).mp h) (by decide)

example : RealPacks 105 45 7 12 55 := (forty_five 0 55).mpr le_rfl

#print axioms forty_five
#print axioms original
end PalletLoading.Peaks
