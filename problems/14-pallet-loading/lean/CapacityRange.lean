import MarkedArray

/-! The one-tile interval on all pairs of one-change profiles.
The statement at the end returns to the original five integers. -/
namespace PalletLoading.OneChange

variable {a b c d p q s t x y n : ℕ}

def mainCount (p q s t d : ℕ) := d*(p+s)*(q+t)+(p+s)+t

def lowerCount (p q s t d : ℕ) :=
  mainCount p q s t d + min q (s*t/(p+1))

def upperCount (p q s t d : ℕ) :=
  mainCount p q s t d + min q (s*t/p) +
    if d=1 ∧ (p+1)*(q+1)≤s*t then 1 else 0

private theorem exact_line (w : Wall a c (p+s) x p) (hc : 0<c) (eq : b=a+c) :
    ((p+s)*b+x)/a=p+s+1 ∧ ((p+s)*b+x)%a/(b-a)=s := by
  have z := w.before
  have a0 : 0<a := by omega
  have pin := w.first
  obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le w.atStep
  have bound : r<c := by
    have de : p-1+1=p := Nat.sub_add_cancel pin
    have lin : (p-1)*c+c=p*c := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,de]
    omega
  have last := w.last
  rw [Nat.add_mul] at last
  have small : r+s*c<a := by omega
  have id : (p+s)*b+x=r+s*c+(p+s+1)*a := by
    rw [eq]
    ring_nf at h ⊢
    omega
  rw [id,Nat.add_mul_div_right _ _ a0,Nat.div_eq_of_lt small,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small,
    show b-a=c by omega,Nat.add_mul_div_right _ _ hc,Nat.div_eq_of_lt bound]
  simp

theorem full (wa : Wall a c (p+s) x p) (ha : Wall a c (q+t) y q)
    (pos : 0<c) (eq : b=a+c) :
    (RealPacks ((p+s)*b+x) ((q+t)*b+y) a b ((p+s+1)*(q+t+1)) ↔
      (p+1)*(q+1) ≤ s*t) ∧
    (RealPacks ((p+s)*b+x) ((q+t)*b+y) a b n → n ≤ (p+s+1)*(q+t+1)) := by
  obtain ⟨w,u⟩ := exact_line wa pos eq
  obtain ⟨h,v⟩ := exact_line ha pos eq
  have a0 : 0<a := by have := wa.before; omega
  have ac : a<b := by omega
  have test := Acceptance.full_short_grid (W:=(p+s)*b+x) (H:=(q+t)*b+y)
    a0 ac (by omega)
  rw [w,h,u,v] at test
  constructor
  · rw [test]
    ring_nf
    omega
  · intro pack
    have lim := (Lines.short_axis_bound a0 ac pack).1
    rwa [w,h] at lim

private theorem extra {p q s t : ℕ} (hh : (p+1)*(q+1) ≤ s*t) :
    q≤s*t/(p+1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0<p+1)).mpr
  rw [Nat.mul_comm]
  rw [Nat.mul_add,mul_one] at hh
  omega

theorem lower_pack (wa : Wall a c (p+s) x p) (ha : Wall a c (q+t) y q)
    (hd : 0<d) (hc : c<a) (pos : 0<c) (side : b=d*a+c) :
    RealPacks ((p+s)*b+x) ((q+t)*b+y) a b (lowerCount p q s t d) :=
  balanced_lower wa ha hd hc pos side

theorem upper_bound (wa : Wall a c (p+s) x p) (ha : Wall a c (q+t) y q)
    (ac : a<b) (pos : 0<c) (hd : 0<d) (side : b=d*a+c) (ord : q≤p)
    (pack : RealPacks ((p+s)*b+x) ((q+t)*b+y) a b n) :
    n ≤ upperCount p q s t d := by
  have lim := upper wa ha ac side ord pack
  unfold upperCount mainCount
  by_cases h : s*t/p ≤ q
  · rw [min_eq_right h]
    omega
  rw [min_eq_left (by omega : q ≤ s*t/p)]
  by_cases one : d=1
  · subst d
    rw [one_mul] at side
    obtain ⟨iffp,ub⟩ := full (n:=n) wa ha pos side
    have le := ub pack
    have eq : (p+s+1)*(q+t+1)=1*(p+s)*(q+t)+(p+s)+t+q+1 := by ring
    split
    · omega
    · by_contra! bad
      have hp := iffp.mp (Samples.restrict pack (by omega))
      omega
  · have h := cap wa ha ac side (by omega) pack
    omega

theorem gap (pp : 0<p) (ord : q≤p) :
    upperCount p q s t d ≤ lowerCount p q s t d+1 := by
  unfold upperCount lowerCount
  by_cases h : q ≤ s*t/(p+1)
  · rw [min_eq_left h]
    split <;> omega
  have lim : s*t/p < s*t/(p+1)+2 := by
    have u := Nat.mod_lt (s*t) (show 0<p+1 by omega)
    have t0 := Nat.div_add_mod (s*t) (p+1)
    rw [Nat.add_mul,one_mul] at t0
    apply (Nat.div_lt_iff_lt_mul pp).mpr
    rw [Nat.add_mul,Nat.mul_comm (s*t/(p+1)) p]
    omega
  have ne : ¬ (d=1 ∧ (p+1)*(q+1)≤s*t) := fun g => h (extra g.2)
  rw [if_neg ne]
  omega

theorem full_attains (wa : Wall a c (p+s) x p) (ha : Wall a c (q+t) y q)
    (pos : 0<c) (eq : b=a+c) (enough : (p+1)*(q+1)≤s*t) :
    RealPacks ((p+s)*b+x) ((q+t)*b+y) a b n ↔ n≤(p+s+1)*(q+t+1) := by
  obtain ⟨iffp,ub⟩ := full (n:=n) wa ha pos eq
  exact ⟨ub,Samples.restrict (iffp.mpr enough)⟩

/-- At most one undecided copy count. Arithmetic hypotheses are on
the scaled input, but the two implications are on unrestricted real
packings in the original units and at the specified request n. -/
theorem interval_original {A B U V g : ℕ} (hg : 0<g) (hu : g ∣ U) (hv : g ∣ V)
    (width : A/g=(p+s)*b+x) (height : B/g=(q+t)*b+y)
    (short : U/g=a) (long : V/g=b)
    (wa : Wall a c (p+s) x p) (ha : Wall a c (q+t) y q)
    (hd : 0<d) (hc : c<a) (pos : 0<c) (side : b=d*a+c) (ord : q≤p) :
    (n≤lowerCount p q s t d → RealPacks A B U V n) ∧
    (RealPacks A B U V n → n≤upperCount p q s t d) ∧
    upperCount p q s t d ≤ lowerCount p q s t d+1 := by
  rw [normalize_factor hg hu hv,width,height,short,long]
  have ac : a<b := by have := Nat.le_mul_of_pos_left a hd; omega
  exact ⟨Samples.restrict (lower_pack wa ha hd hc pos side),
    upper_bound wa ha ac pos hd side ord, gap wa.first ord⟩

#print axioms full_attains
#print axioms gap
#print axioms interval_original

end PalletLoading.OneChange
