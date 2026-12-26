import OneChange

/-! Two split steps for an infinite family. The certificate uses an
eight-grid half, its half-turn, and one grid at the top. -/
namespace PalletLoading.OneChange
open Grids Samples Lines

variable {W H A B a b c d p q s t x y z n : ℕ}

private def back (W H : ℕ) (u : Box) : Box :=
  ⟨W-(u.x+u.w), H-(u.y+u.h), u.w, u.h⟩

/-- A half whose boxes project no farther than B in height,
except possibly on the right half in the next c rows. -/
private def Half (W B c : ℕ) (u : Box) : Prop :=
  u.x+u.w ≤ W ∧ u.y+u.h ≤ B+c ∧ (u.y+u.h ≤ B ∨ W ≤ 2*u.x)

private theorem back_pair {u v : Box} (h : Apart u v)
    (f : Half W B c u) (g : Half W B c v) :
    Apart (back W (2*B+c) u) (back W (2*B+c) v) := by
  unfold Half at f g
  dsimp [Apart,back] at h ⊢
  omega

private theorem reflected (L : List Box)
    (al : ∀ u ∈ L, Aligned a b u)
    (inside : ∀ u ∈ L, Half W B c u) (sep : L.Pairwise Apart) :
    Cert W (2*B+c) a b (L.length+L.length)
      ((L.map Weight).sum+(L.map Weight).sum) := by
  let R := back W (2*B+c)
  have ok : ∀ u ∈ L ++ L.map R, Aligned a b u := by
    intro u hu
    rcases List.mem_append.mp hu with h|h
    · exact al _ h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact al v hv
  have fit : ∀ u ∈ L ++ L.map R, Within W (2*B+c) u := by
    intro u hu
    rcases List.mem_append.mp hu with h|h
    · have g := inside u h
      unfold Within
      unfold Half at g
      omega
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      have g := inside v hv
      unfold Half at g
      dsimp [Within,R,back]
      omega
  have pair : (L ++ L.map R).Pairwise Apart := by
    rw [List.pairwise_append]
    refine ⟨sep,?_,?_⟩
    · rw [List.pairwise_map]
      rw [List.pairwise_iff_get] at sep ⊢
      intro i j ij
      exact back_pair (sep i j ij) (inside _ (L.get_mem i)) (inside _ (L.get_mem j))
    · intro u hu w hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      have g := inside u hu
      have h := inside v hv
      unfold Half at g h
      dsimp [Apart,R,back]
      omega
  have cert := list_cert _ ok fit pair
  simpa [List.map_map,Function.comp_def,Weight,R,back] using cert

private def lowerHalf (P Z T U V a Y c : ℕ) : List Box :=
  [⟨0,0,Z,3*Y+a⟩, ⟨Z,0,P,2*Y+a⟩,
   ⟨P+Z,0,T,2*(Y+c)⟩, ⟨Z+T,2*(Y+c),P,2*Y+a⟩,
   ⟨Z,2*Y+a,T,Y+c⟩, ⟨0,3*Y+a,U,Y+c⟩,
   ⟨U,3*Y+a+c,Z,Y⟩, ⟨U+Z,3*Y+a+c,V,Y+c⟩]

private theorem lower_geometry {P Z T U V Y : ℕ}
    (xz : U≤Z) (xp : P≤T) (endX : U+V=T) (slack : 2*c≤a)
    (cross : P+Z+T ≤ 2*(U+Z)) :
    (∀ u ∈ lowerHalf P Z T U V a Y c, Half (P+Z+T) (4*Y+a+c) c u) ∧
    (lowerHalf P Z T U V a Y c).Pairwise Apart := by
  constructor
  · simp [lowerHalf,Half]
    all_goals omega
  · simp [lowerHalf,List.pairwise_cons,Apart]
    all_goals omega

private theorem lower_cert {k : ℕ} (zp : z+k=p)
    (side : b=d*a+c) (slack : 2*c≤a) (pw : p*c ≤ a)
    (cross : p*b+z*b+(d*p+1)*a ≤ 2*(d*z*a+z*b)) :
    Cert (p*b+z*b+(d*p+1)*a) (2*(4*(d*a)+a+c)+c) a b 16
      ((2*((2*p+z)*(4*d+1)+4))*(a*b)) := by
  have xz : d*z*a ≤ z*b := by
    rw [side,mul_add]
    exact le_trans (le_of_eq (show d*z*a=z*(d*a) by ring)) (Nat.le_add_right _ _)
  have xp : p*b ≤ (d*p+1)*a := by
    rw [side,mul_add,add_mul,one_mul]
    exact Nat.add_le_add (le_of_eq (by ring)) pw
  have endX : d*z*a+(d*k+1)*a=(d*p+1)*a := by rw [← zp]; ring
  obtain ⟨fit,sep⟩ := lower_geometry xz xp endX slack cross
  let L := lowerHalf (p*b) (z*b) ((d*p+1)*a) (d*z*a) ((d*k+1)*a) a (d*a) c
  have al : ∀ u ∈ L, Aligned a b u := by
    have da (f : ℕ) : a ∣ f*(d*a)+a := dvd_add
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) (dvd_refl _)
    intro u hu
    simp only [L,lowerHalf,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inr ⟨dvd_mul_left _ _,da 3⟩
    · exact Or.inr ⟨dvd_mul_left _ _,da 2⟩
    · exact Or.inl ⟨dvd_mul_left _ _,by dsimp; rw [← side]; exact dvd_mul_left _ _⟩
    · exact Or.inr ⟨dvd_mul_left _ _,da 2⟩
    · exact Or.inl ⟨dvd_mul_left _ _,dvd_of_eq side⟩
    · exact Or.inl ⟨dvd_mul_left _ _,dvd_of_eq side⟩
    · exact Or.inr ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩
    · exact Or.inl ⟨dvd_mul_left _ _,dvd_of_eq side⟩
  have h := reflected L al fit sep
  have am : (L.map Weight).sum = ((2*p+z)*(4*d+1)+4)*(a*b) := by
    simp only [L,lowerHalf,Weight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    rw [side,← zp]
    ring
  rw [am] at h
  rw [show 2*((2*p+z)*(4*d+1)+4)*(a*b) =
    ((2*p+z)*(4*d+1)+4)*(a*b)+((2*p+z)*(4*d+1)+4)*(a*b) by ring]
  exact h

theorem split_lower (wa : Wall a c (p+(p+z)) x p) (ha : Wall a c (q+3) y q)
    (ac : a<b) (side : b=d*a+c) (le : z<p) (q6 : 6≤q) (ord : q≤p)
    (e : 2*p+1≤3*z) (hd : 2≤d) :
    RealPacks ((p+(p+z))*b+x) ((q+3)*b+y) a b
      (d*(p+(p+z))*(q+3)+(p+(p+z))+3+5) := by
  have low := wa.atStep
  have last := wa.last
  have a0 : 0<a := by have := wa.before; omega
  have pw : p*c ≤ a := by
    rw [add_mul,add_mul] at last
    omega
  have slack : 2*c≤a := (Nat.mul_le_mul_right c (show 2≤p by omega)).trans pw
  have cross : p*b+z*b+(d*p+1)*a ≤ 2*(d*z*a+z*b) := by
    have lim := Nat.mul_le_mul_right (d*a) e
    have min := Nat.mul_le_mul_right a hd
    rw [Nat.add_mul,one_mul] at lim
    rw [side]
    ring_nf at lim min pw ⊢
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le.le
  have h := lower_cert hk.symm side slack pw cross
  let r := d*(q-5)-1
  have pos : 1≤d*(q-5) := Nat.mul_pos (by omega) (by omega)
  have eq : r+1+d*5=d*q := by
    unfold r
    rw [Nat.sub_add_cancel pos,← mul_add,Nat.sub_add_cancel (by omega : 5≤q)]
  let top : Box := ⟨0,0,(2*p+z)*b,r*a⟩
  have inside : Within (p*b+z*b+(d*p+1)*a) (r*a) top := by
    have extra := (show p*b ≤ (d*p+1)*a by
      rw [side,mul_add,add_mul,one_mul]
      exact Nat.add_le_add (le_of_eq (by ring)) pw)
    dsimp [Within,top]
    rw [add_mul, Nat.mul_assoc 2 p b]
    omega
  have app := h.above (one top (Or.inr ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩) inside)
  have w : p*b+z*b+(d*p+1)*a ≤ (p+(p+z))*b+x := by
    rw [side]
    ring_nf at low ⊢
    omega
  have ht : 2*(4*(d*a)+a+c)+c+r*a ≤ (q+3)*b+y := by
    have mul := congrArg (· * a) eq
    have ly := ha.atStep
    rw [side]
    ring_nf at mul ly ⊢
    omega
  have am : 2*((2*p+z)*(4*d+1)+4)*(a*b)+top.w*top.h =
      (d*(p+(p+z))*(q+3)+(p+(p+z))+3+5)*(a*b) := by
    dsimp [top]
    calc
      _ = ((r+1+d*5)*(2*p+z)+(3*d+1)*(2*p+z)+8)*(a*b) := by ring
      _ = _ := by rw [eq]; ring
  rw [am] at app
  exact (app.enlarge w ht).sound a0 (by omega)

/-- For every wall pair with these two profiles this family is exact.
The side conditions are arithmetic only. -/
theorem split_sharp (wa : Wall a c (p+(p+z)) x p) (ha : Wall a c (q+3) y q)
    (ac : a<b) (side : b=d*a+c) (le : z<p) (q6 : 6≤q) (ord : q≤p)
    (e : 2*p+1≤3*z) (hd : 2≤d) :
    RealPacks ((p+(p+z))*b+x) ((q+3)*b+y) a b n ↔
      n ≤ d*(p+(p+z))*(q+3)+(p+(p+z))+3+5 := by
  refine ⟨fun pack => ?_, Samples.restrict (split_lower wa ha ac side le q6 ord e hd)⟩
  have h := upper wa ha ac side ord pack
  have g : (p+z)*3/p≤5 := by
    have := (Nat.div_lt_iff_lt_mul wa.first).mpr
      (show (p+z)*3 < 6*p by omega)
    omega
  omega

theorem split_original {A B U V g : ℕ} (hg : 0<g) (hu : g ∣ U) (hv : g ∣ V)
    (width : A/g=(p+(p+z))*b+x) (height : B/g=(q+3)*b+y)
    (short : U/g=a) (long : V/g=b)
    (wa : Wall a c (p+(p+z)) x p) (ha : Wall a c (q+3) y q)
    (ac : a<b) (side : b=d*a+c) (le : z<p) (q6 : 6≤q) (ord : q≤p)
    (e : 2*p+1≤3*z) (hd : 2≤d) :
    RealPacks A B U V n ↔ n ≤ d*(p+(p+z))*(q+3)+(p+(p+z))+3+5 := by
  rw [normalize_factor hg hu hv,width,height,short,long]
  exact split_sharp wa ha ac side le q6 ord e hd

theorem example369 (n : ℕ) : RealPacks 519 250 13 27 n ↔ n≤369 :=
  split_sharp (p:=7) (q:=6) (x:=6) (y:=7) (a:=13) (b:=27)
    (z:=5) (c:=1) (d:=2) (by constructor <;> decide)
    (by constructor <;> decide) (by decide) rfl (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem example575 (n : ℕ) : RealPacks 1007 381 18 37 n ↔ n≤575 :=
  split_sharp (p:=10) (q:=7) (x:=8) (y:=11) (a:=18) (b:=37)
    (z:=7) (c:=1) (d:=2) (by constructor <;> decide)
    (by constructor <;> decide) (by decide) rfl (by decide)
    (by decide) (by decide) (by decide) (by decide)

#print axioms split_lower
#print axioms split_sharp
#print axioms split_original
#print axioms example369
#print axioms example575

end PalletLoading.OneChange
