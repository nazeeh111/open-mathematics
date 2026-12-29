import HoleCharge
import KernelFill

/-! For each pinwheel arm one side is an incremented margin, the
other an ordinary margin. Opposite signs give one aligned rectangle.
Equal signs allow the other dimension to be split into two bands. -/

namespace PalletLoading.Hole
open Lines Grids

variable {a b W H x y m u v r s : ℕ}

def Pair (m x y : ℕ) : Prop := (m∣x ∧ m∣y) ∨ (m∣x+1 ∧ m∣y+1)

private theorem high (hm : 1<m) (room : W=x+1+r) (left : x%m=0)
    (width : W%m=1) : m∣x ∧ m∣r := by
  have e : x+1 ≡ W [MOD m] := by
    show (x+1)%m=W%m
    rw [Nat.add_mod,left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hm,width]
  have f : m∣W-(x+1) := (Nat.modEq_iff_dvd' (by omega : x+1≤W)).mp e
  rw [show W-(x+1)=r by omega] at f
  exact ⟨Nat.dvd_of_mod_eq_zero left,f⟩

private theorem low (hm : 1<m) (room : W=x+1+r) (left : x%m+1=m)
    (width : W%m+1=m) : m∣x+1 ∧ m∣r+1 := by
  have e : x ≡ W [MOD m] := by show x%m=W%m; omega
  have f : m∣W-x := (Nat.modEq_iff_dvd' (by omega : x≤W)).mp e
  rw [show W-x=r+1 by omega] at f
  refine ⟨Nat.dvd_of_mod_eq_zero ?_,f⟩
  rw [Nat.add_mod,Nat.mod_eq_of_lt hm,left,Nat.mod_self]

theorem Sign.pairs (hm : 1<m) (p : Sign m W H x y) (w : W=x+1+r) (h : H=y+1+s) :
    Pair m x y ∧ Pair m y r ∧ Pair m r s ∧ Pair m s x := by
  rcases p with ⟨i,j,k,l⟩|⟨i,j,k,l⟩
  · obtain ⟨u,v⟩ := high hm w k i
    obtain ⟨g,f⟩ := high hm h l j
    exact ⟨.inl ⟨u,g⟩,.inl ⟨g,v⟩,.inl ⟨v,f⟩,.inl ⟨f,u⟩⟩
  · obtain ⟨u,v⟩ := low hm w k i
    obtain ⟨g,f⟩ := low hm h l j
    exact ⟨.inr ⟨u,g⟩,.inr ⟨g,v⟩,.inr ⟨v,f⟩,.inr ⟨f,u⟩⟩

private theorem fill (ha : 1<a) (hb : 1<b) (cop : a.Coprime b) (bound : a*b≤W+1) :
    Fill a b W := by
  have eq := Fronts.small_sum (show 0<a by omega) (show 0<b by omega)
  obtain ⟨i,j,t,⟨u,e⟩,⟨v,f⟩⟩ := Fronts.fill_level (z:=W) (by omega) (by omega) cop (by omega)
  exact ⟨u,v,by rw [← t,e,f,mul_comm u,mul_comm v]⟩

private theorem slab (ha : 1<a) (hb : 1<b) (cop : a.Coprime b)
    (div : a*b∣W) (bound : a*b≤H+1) : Cert W H a b 2 (W*H) := by
  obtain ⟨r,e⟩ := div
  rw [e,mul_comm (a*b)]
  exact (fill ha hb cop bound).strip r

theorem arm (ha : 1<a) (hb : 1<b) (cop : a.Coprime b)
    (hu : 0<u) (p : Pair a u v) (q : Pair b u v) :
    Cert (u+1) v a b 2 ((u+1)*v) := by
  rcases p with ⟨i,j⟩|⟨i,j⟩ <;> rcases q with ⟨k,l⟩|⟨k,l⟩
  · have size := Nat.le_of_dvd hu (cop.mul_dvd_of_dvd_of_dvd i k)
    have c := slab ha hb cop (cop.mul_dvd_of_dvd_of_dvd j l)
      (show a*b≤u+1+1 by omega)
    rw [mul_comm (u+1)]
    exact c.turn
  · have h : Aligned a b ⟨0,0,u+1,v⟩ := Or.inr ⟨k,j⟩
    exact (one _ h (by simp [Within])).weaken (by decide) le_rfl
  · have h : Aligned a b ⟨0,0,u+1,v⟩ := Or.inl ⟨i,l⟩
    exact (one _ h (by simp [Within])).weaken (by decide) le_rfl
  · exact slab ha hb cop (cop.mul_dvd_of_dvd_of_dvd i k)
      (Nat.le_of_dvd (Nat.succ_pos v) (cop.mul_dvd_of_dvd_of_dvd j l))

theorem flipped (ha : 1<a) (hb : 1<b) (cop : a.Coprime b)
    (hu : 0<u) (p : Pair a u v) (q : Pair b u v) :
    Cert v (u+1) a b 2 (v*(u+1)) := by
  rw [mul_comm v]
  exact (arm ha hb cop hu p q).turn

#print axioms Sign.pairs
#print axioms arm
end PalletLoading.Hole
