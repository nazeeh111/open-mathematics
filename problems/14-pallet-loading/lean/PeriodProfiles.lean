import AxisChange
import Mathlib.Tactic.Linarith

/-! Equal line capacities on both axes. A constant number of comparisons
suffices even with many increases in the number of short sides. -/
namespace PalletLoading.PeriodProfiles
open AxisChange

variable {a b d p D r Q R x y i k u : ℕ}

structure Match (a p r Q x : ℕ) : Prop where
  enough : p≤Q
  first : x+(p-1)*r<a
  lo : Q/p*a≤x+(Q/p)*(p*r)
  hi : x+(p-1)*r+(Q/p-1)*(p*r) < (Q/p-1)*a+a
  rem : x+Q*r<Q/p*a+a

private theorem lower (last : k*a≤x+k*u) (le : i≤k) :
    i*a≤x+i*u := by
  by_cases e : a≤u
  · have := Nat.mul_le_mul_left i e
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  have := Nat.mul_le_mul_left j (show u≤a by omega)
  rw [Nat.add_mul,Nat.add_mul] at last
  omega

private theorem upper (first : x<a) (last : x+k*u<k*a+a) (le : i≤k) :
    x+i*u<i*a+a := by
  by_cases e : u≤a
  · have := Nat.mul_le_mul_left i e
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  have := Nat.mul_le_mul_left j (show a≤u by omega)
  rw [Nat.add_mul,Nat.add_mul] at last
  omega

theorem Match.equal (m : Match a p r Q x) (pa : 0<a) (pp : 0<p)
    (i : ℕ) (le : i≤Q) : (x+i*r)/a=i/p := by
  have hi : i/p≤Q/p := Nat.div_le_div_right le
  have mul := Nat.div_mul_le_self i p
  have l := lower m.lo hi
  have b : i/p*a≤x+i*r := by
    have t := Nat.mul_le_mul_right r mul
    rw [Nat.mul_assoc] at t
    omega
  have top : x+i*r < (i/p+1)*a := by
    rw [Nat.succ_mul]
    by_cases h : i/p=Q/p
    · have mulR := Nat.mul_le_mul_right r le
      have bd := m.rem
      rw [h]
      omega
    have e := upper m.first m.hi (show i/p≤Q/p-1 by omega)
    have t := (Nat.div_lt_iff_lt_mul pp).1 (Nat.lt_succ_self (i/p))
    rw [Nat.succ_mul] at t
    have q := Nat.mul_le_mul_right r (show i≤p-1+i/p*p by omega)
    rw [Nat.add_mul,Nat.mul_assoc] at q
    omega
  have lb := (Nat.le_div_iff_mul_le pa).2 b
  have := (Nat.div_lt_iff_lt_mul pa).2 top
  omega

theorem Match.lines (m : Match a p r Q x) (ap : 0<a) (pp : 0<p)
    (xb : x<b) (side : b=d*a+r) (side' : D=d*p+1) (i j : ℕ) :
    i*a+j*b≤Q*b+x ↔ i*p+j*D≤Q*D := by
  by_cases h : Q<j
  · have l := Nat.mul_le_mul_right b (show Q+1 ≤ j from h)
    have z := Nat.mul_le_mul_right D (show Q+1 ≤ j from h)
    rw [Nat.succ_mul] at l z
    omega
  obtain ⟨u,eq⟩ := Nat.exists_eq_add_of_le (show j≤Q by omega)
  have q := m.equal ap pp u (by omega)
  rw [eq,Nat.add_mul,Nat.add_mul]
  have l : i*a+j*b≤j*b+u*b+x ↔ i≤(u*b+x)/a := by
    rw [Nat.le_div_iff_mul_le ap];omega
  have k : i*p+j*D≤j*D+u*D ↔ i≤u*D/p := by
    rw [Nat.le_div_iff_mul_le pp];omega
  rw [l,k,side,side',show u*(d*a+r)+x=x+u*r+u*d*a by ring,
    show u*(d*p+1)=u+u*d*p by ring,Nat.add_mul_div_right _ _ ap,
    Nat.add_mul_div_right _ _ pp,q]

theorem transfer (w : Match a p r Q x) (h : Match a p r R y)
    (ap : 0<a) (pp : 0<p) (xb : x<b) (yb : y<b)
    (side : b=d*a+r) (side' : D=d*p+1) (n : ℕ) :
    RealPacks (Q*b+x) (R*b+y) a b n ↔ RealPacks (Q*D) (R*D) p D n :=
  AxisChange.equivalent ap (by omega) pp (by omega)
    (w.lines ap pp xb side side') (h.lines ap pp yb side side')

#print axioms Match.equal
#print axioms transfer
end PalletLoading.PeriodProfiles
