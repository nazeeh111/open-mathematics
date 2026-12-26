import CapacityRange

/-! A one-tile interval when each wall contains at least one
complete period and both are multiples of the longer tile side. -/
namespace PalletLoading.LongMultiples
open Grids Samples Lines Finset OneChange

variable {a b s t d k l m e W H n : ℕ}

/-- Only used for the existence proof. The algorithm indexes the
original marked array directly. -/
private theorem singletons (p : RealPacks W H a b n) :
    Cert W H a b n (n*(a*b)) := by
  obtain ⟨c,r,x,y,dim,ins,sep⟩ := real_iff_nat.mp p
  let z (i : Fin n) : Box := ⟨x i,y i,c i,r i⟩
  refine ⟨Fin n,inferInstance,z,by simp,?_,ins,sep,?_⟩
  · intro i
    dsimp only [z,Aligned]
    rcases dim i with ⟨u,v⟩|⟨u,v⟩
    · exact Or.inl ⟨dvd_of_eq u.symm,dvd_of_eq v.symm⟩
    · exact Or.inr ⟨dvd_of_eq u.symm,dvd_of_eq v.symm⟩
  · have size (i : Fin n) : (z i).w*(z i).h=a*b := by
      dsimp only [z]
      rcases dim i with ⟨u,v⟩|⟨u,v⟩ <;> simp [u,v,Nat.mul_comm]
    simp_rw [size]
    simp

private theorem add_strips (ap : 0<a) (bp : 0<b)
    (p : RealPacks ((a+s)*b) ((a+t)*b) a b m) (k l : ℕ) :
    RealPacks (((k+1)*a+s)*b) (((l+1)*a+t)*b) a b
      (m+((a+s)*b*l+k*((l+1)*a+t)*b)) := by
  let top : Box := ⟨0,0,(a+s)*b,l*b*a⟩
  let side : Box := ⟨0,0,k*b*a,((l+1)*a+t)*b⟩
  have u := one top (a:=a) (b:=b) (Or.inr ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩)
    (show Within ((a+s)*b) (l*b*a) top by simp [Within,top])
  have v := one side (a:=a) (b:=b) (Or.inl ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩)
    (show Within (k*b*a) (((l+1)*a+t)*b) side by simp [Within,side])
  have first := (singletons p).above u
  rw [show (a+t)*b+l*b*a=((l+1)*a+t)*b by ring] at first
  have full := first.next v
  have cnt : m*(a*b)+top.w*top.h+side.w*side.h =
      (m+((a+s)*b*l+k*((l+1)*a+t)*b))*(a*b) := by
    dsimp only [top,side]
    ring
  rw [show (a+s)*b+k*b*a=((k+1)*a+s)*b by ring,cnt] at full
  exact full.sound ap bp

private theorem pieces (aa : 1<a) (hs : s<a) (ht : t<a)
    (side : b=d*a+1) :
    ((k+1)*a+s)*((l+1)*a+t)*b/a =
      mainCount a a s t d + s*t/a + ((a+s)*b*l+k*((l+1)*a+t)*b) ∧
    s*t/a≤a := by
  have q : ((k+1)*a+s)*((l+1)*a+t)*b =
      s*t+a*(mainCount a a s t d+((a+s)*b*l+k*((l+1)*a+t)*b)) := by
    unfold mainCount
    rw [side]
    ring
  have le : s*t/a≤a :=
    le_trans (Nat.div_le_div_right (Nat.mul_le_mul hs.le ht.le))
      (le_of_eq (Nat.mul_div_cancel_left a (by omega)))
  rw [q,Nat.add_mul_div_left _ _ (by omega)]
  exact ⟨by omega,le⟩

private theorem area (p : RealPacks W H a b n) :
    n*(a*b) ≤ W*H := by
  obtain ⟨Z,g⟩ := integer_boxes p
  have h := card_le_card g.sub
  unfold cover at h
  rw [card_biUnion (by intro i _ j _ ne; exact g.sep i j ne)] at h
  have ac (i : Fin n) : (Z i).cells.card = a*b := by
    rw [Box.size]
    rcases g.dir i with ⟨s,t⟩|⟨s,t⟩ <;> simp [s,t,Nat.mul_comm]
  rw [sum_congr rfl (fun i _ => ac i)] at h
  simpa [board] using h

theorem interval (aa : 1<a) (hs : s<a) (ht : t<a) (hd : 0<d)
    (side : b=d*a+1) :
    (n+1≤((k+1)*a+s)*((l+1)*a+t)*b/a →
        RealPacks (((k+1)*a+s)*b) (((l+1)*a+t)*b) a b n) ∧
    (RealPacks (((k+1)*a+s)*b) (((l+1)*a+t)*b) a b n →
        n≤((k+1)*a+s)*((l+1)*a+t)*b/a) := by
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  constructor
  · intro enough
    have ax (i : ℕ) (hi : i<a) : Wall a 1 (a+i) 0 a := by
      constructor <;> (try simp only [mul_one,add_zero]) <;> omega
    have lo := lower_pack (ax s hs) (ax t ht) hd aa (by decide) side
    simp only [add_zero] at lo
    apply restrict (add_strips ap bp lo k l)
    have near := gap (s:=s) (t:=t) (d:=d) ap (le_refl a)
    obtain ⟨divs,le⟩ := pieces (k:=k) (l:=l) aa hs ht side
    unfold upperCount at near
    rw [min_eq_right le] at near
    omega
  · intro p
    apply (Nat.le_div_iff_mul_le ap).2
    apply le_of_mul_le_mul_right _ bp
    calc
      n*a*b = n*(a*b) := by ring
      _ ≤ _ := area p
      _ = _ := by ring

theorem original {A B U V g : ℕ} (hg : 0<g) (hu : g ∣ U) (hv : g ∣ V)
    (width : A/g=((k+1)*a+s)*b) (height : B/g=((l+1)*a+t)*b)
    (short : U/g=a) (long : V/g=b) (aa : 1<a) (hs : s<a) (ht : t<a)
    (hd : 0<d) (side : b=d*a+1) :
    (n+1≤((k+1)*a+s)*((l+1)*a+t)*b/a → RealPacks A B U V n) ∧
    (RealPacks A B U V n → n≤((k+1)*a+s)*((l+1)*a+t)*b/a) := by
  rw [normalize_factor hg hu hv,width,height,short,long]
  exact interval aa hs ht hd side

#print axioms interval
#print axioms original
end PalletLoading.LongMultiples
