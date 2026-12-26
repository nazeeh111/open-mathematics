import OneChange
import FullGrid

/-! A staircase spanning several full periods. The lower bound
uses three boxes per step and two rectangular strips. -/
namespace PalletLoading.StepRun
open Grids Samples Lines Finset

variable {a b s t d m e j i k r L N n : ℕ}

private def piece (p q b z x y : ℕ) (h : Fin 3) : Box :=
  if h=0 then ⟨0,y-1,x,b⟩
  else if h=1 then ⟨x,y,q,z⟩
  else ⟨x+q,if x=p then 0 else y,p-x,b⟩

private theorem fit {p q x y z B : ℕ}
    (sz : b=z+1) (le : x≤p) (room : b≤B)
    (base : y+z≤B) (last : y+z=B → x=p) (h : Fin 3) :
    Within (p+q) B (piece p q b z x y h) := by
  unfold Within piece
  split_ifs <;> simp only <;> omega

private theorem one_step {p q x y z : ℕ}
    (i j : Fin 3) (ne : i≠j) :
    Apart (piece p q b z x y i) (piece p q b z x y j) := by
  unfold Apart piece
  split_ifs <;> simp only <;> omega

private theorem two_steps {p q x y u v z : ℕ}
    (sz : b=z+1) (le : x≤p) (le' : u≤p) (up : y+b≤v)
    (start : y=0 → x=0) (slide : y+b=v → u≤x+q)
    (i j : Fin 3) :
    Apart (piece p q b z x y i) (piece p q b z u v j) := by
  unfold Apart piece
  split_ifs <;> simp only <;> omega

private theorem mass {p q x y z : ℕ} (le : x≤p) :
    ∑ i : Fin 3, Weight (piece p q b z x y i) = p*b+q*z := by
  simp [Fin.sum_univ_succ,Weight,piece]
  have f := congrArg (· * b) (Nat.sub_add_cancel le)
  dsimp only at f
  rw [Nat.add_mul] at f
  omega

private def offset (a d s P i : ℕ) := min (i*(d*s)) P * a

private theorem step {u P : ℕ} (side : b=d*a+1) :
    offset a d s P (u+1) ≤ offset a d s P u+s*b := by
  have q : min ((u+1)*(d*s)) P ≤ min (u*(d*s)) P+d*s := by
    rw [Nat.succ_mul]
    omega
  have h := Nat.mul_le_mul_right a q
  unfold offset
  rw [Nat.add_mul (min (u*(d*s)) P)] at h
  have j : d*s*a≤s*b := by rw [side]; ring_nf; omega
  omega

theorem capped {P : ℕ} (tp : 0<t) (side : b=d*a+1)
    (run : P ≤ t*(d*s)) :
    Cert (P*a+s*b) (t*b+d*a) a b ((t+1)*3)
      ((t+1)*(P+s*d)*(a*b)) := by
  let f (u : Fin (t+1) × Fin 3) :=
    piece (P*a) (s*b) b (d*a) (offset a d s P u.1) (u.1.val*b) u.2
  have le (i : ℕ) : offset a d s P i ≤ P*a :=
    Nat.mul_le_mul_right _ (min_le_right _ _)
  have bp : 0<b := by omega
  have start (i : ℕ) (eq : i*b=0) : offset a d s P i=0 := by
    have h : i=0 := Nat.eq_of_mul_eq_mul_right bp (by simpa using eq)
    simp [offset,h]
  refine ⟨Fin (t+1) × Fin 3, inferInstance, f, by simp, ?_, ?_, ?_, ?_⟩
  · intro u
    have p : a ∣ P*a := dvd_mul_left _ _
    have x : a ∣ offset a d s P u.1 := dvd_mul_left _ _
    dsimp [f,piece]
    split_ifs
    · exact Or.inl ⟨x,dvd_refl _⟩
    · exact Or.inr ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩
    all_goals exact Or.inl ⟨Nat.dvd_sub p x,dvd_refl _⟩
  · rintro ⟨i,j⟩
    have ib := Nat.mul_le_mul_right b (show i.val≤t by omega)
    have tb := Nat.mul_le_mul_right b (show 1≤t from tp)
    rw [one_mul] at tb
    apply fit (y:=i.val*b) side (le i.val) (by omega) (by omega)
    intro eq
    have et : i.val=t := Nat.eq_of_mul_eq_mul_right bp (by omega)
    simp [offset,et,min_eq_right run]
  · rintro ⟨i,j⟩ ⟨v,w⟩ ne
    have ordered (i v : Fin (t+1)) (j w : Fin 3) (lt : i<v) :
        Apart (f (i,j)) (f (v,w)) := by
      have iv := Nat.mul_le_mul_right b (show i.val+1 ≤ v.val from lt)
      rw [Nat.succ_mul] at iv
      apply two_steps side (le _) (le _) iv (start _)
      intro eq
      have vs : i.val+1=v.val := Nat.eq_of_mul_eq_mul_right bp (by rw [Nat.succ_mul];exact eq)
      rw [← vs]
      exact step side
    rcases lt_trichotomy i v with h|h|h
    · exact ordered i v j w h
    · subst v
      exact one_step j w (by rintro rfl; exact ne rfl)
    · have other := ordered v i w j h
      unfold Apart at other ⊢
      omega
  · rw [Fintype.sum_prod_type]
    have eq (i : Fin (t+1)) :
        ∑ j : Fin 3, (f (i,j)).w * (f (i,j)).h = P*a*b+s*b*(d*a) :=
      mass (le i)
    simp_rw [eq]
    simp only [Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact le_of_eq (by ring)

theorem core (tp : 0<t) (side : b=d*a+1)
    (run : m*b ≤ t*(d*s)) :
    Cert ((m*a+s)*b) (t*b+d*a) a b ((t+1)*3)
      ((t+1)*(m*b+s*d)*(a*b)) := by
  rw [show (m*a+s)*b=m*b*a+s*b by ring]
  exact capped tp side run

private theorem area {W H : ℕ} (pack : RealPacks W H a b n) :
    n*(a*b) ≤ W*H := by
  obtain ⟨Z,g⟩ := integer_boxes pack
  have h := card_le_card g.sub
  unfold cover at h
  rw [card_biUnion (by intro i _ j _ ne; exact g.sep i j ne)] at h
  have ac (i : Fin n) : (Z i).cells.card = a*b := by
    rw [Box.size]
    rcases g.dir i with ⟨s,t⟩|⟨s,t⟩ <;> simp [s,t,Nat.mul_comm]
  rw [sum_congr rfl (fun i _ => ac i)] at h
  simpa [board] using h

private theorem close {P R : ℕ} (ap : 0<a) (bp : 0<b)
    (c : Cert (P*b) (R*b) a b k (N*(a*b))) (rem : e<a)
    (eq : P*R*b=N*a+e) :
    RealPacks (P*b) (R*b) a b n ↔ n≤P*R*b/a := by
  constructor
  · intro p
    apply (Nat.le_div_iff_mul_le ap).2
    apply le_of_mul_le_mul_right _ bp
    calc
      n*a*b = n*(a*b) := by ring
      _ ≤ P*b*(R*b) := area p
      _ = P*R*b*b := by ring
  · intro h
    apply restrict (c.sound ap bp)
    rw [Nat.le_div_iff_mul_le ap,eq] at h
    by_contra! bad
    have lt := Nat.mul_le_mul_right a (show N+1≤n by omega)
    rw [Nat.succ_mul] at lt
    omega

theorem sharp (ap : 0<a) (lp : 0<L) (tp : 0<t)
    (side : b=d*a+1) (prod : s*t=m*a+e) (rem : e<a) (de : m≤d*e) :
    RealPacks (((m+k)*a+s)*b) ((L*a+t)*b) a b n ↔
      n≤((m+k)*a+s)*(L*a+t)*b/a := by
  have bp : 0<b := by omega
  have run : m*b ≤ t*(d*s) := by
    rw [side,show t*(d*s)=d*(s*t) by ring,prod]
    ring_nf
    omega
  have db : d≤L*b := by
    have h := Nat.mul_le_mul_left d (show 1≤a from ap)
    have l := Nat.mul_le_mul_right b (show 1≤L from lp)
    rw [mul_one] at h
    rw [one_mul] at l
    omega
  obtain ⟨r,dr⟩ := Nat.exists_eq_add_of_le db
  let top : Box := ⟨0,0,(m*a+s)*b,r*a⟩
  let ext : Box := ⟨0,0,k*b*a,(L*a+t)*b⟩
  have up := one top (a:=a) (b:=b) (Or.inr ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩)
    (show Within ((m*a+s)*b) (r*a) top from by simp [Within,top])
  have more := one ext (a:=a) (b:=b) (Or.inl ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩)
    (show Within (k*b*a) ((L*a+t)*b) ext from by simp [Within,ext])
  have comb := (core tp side run).above up
  have height : t*b+d*a+r*a=(L*a+t)*b := by
    calc
      _ = t*b+(d+r)*a := by ring
      _ = _ := by rw [← dr];ring
  rw [height] at comb
  have cert := comb.next more
  rw [show (m*a+s)*b+k*b*a=((m+k)*a+s)*b by ring] at cert
  let V := (t+1)*(m*b+s*d)+(m*a+s)*r+k*b*(L*a+t)
  have cnt : (t+1)*(m*b+s*d)*(a*b)+top.w*top.h+ext.w*ext.h=V*(a*b) := by
    dsimp [V,top,ext]
    ring
  rw [cnt] at cert
  apply close ap bp cert rem
  suffices h : ((m+k)*a+s)*(L*a+t)*b+(m*a+s)*d*a=V*a+e+(m*a+s)*d*a from Nat.add_right_cancel h
  calc
    _ = (m*a+s)*(L*b)*a + (m*a+s)*t*b + k*b*(L*a+t)*a + (m*a+s)*d*a := by ring
    _ = _ := by
      rw [dr]
      dsimp [V]
      rw [side]
      have z := prod
      ring_nf at z ⊢
      omega

/-- Both implications use the original five numbers, with real translations. -/
theorem original {A B U V g : ℕ} (hg : 0<g) (hu : g ∣ U) (hv : g ∣ V)
    (width : A/g=((m+k)*a+s)*b) (height : B/g=(L*a+t)*b)
    (short : U/g=a) (long : V/g=b)
    (ap : 0<a) (lp : 0<L) (tp : 0<t)
    (side : b=d*a+1) (prod : s*t=m*a+e) (rem : e<a) (de : m≤d*e) :
    RealPacks A B U V n ↔ n≤((m+k)*a+s)*(L*a+t)*b/a := by
  rw [normalize_factor hg hu hv,width,height,short,long]
  exact sharp ap lp tp side prod rem de

theorem example1178 (n : ℕ) : RealPacks 725 325 8 25 n ↔ n≤1178 := by
  exact sharp (a:=8) (b:=25) (m:=3) (k:=0) (s:=5) (L:=1) (t:=5)
    (d:=3) (e:=1) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide)

#print axioms capped
#print axioms core
#print axioms original
#print axioms example1178
#print axioms sharp
end PalletLoading.StepRun
