import GridReturn
import GridSegment

/-! A common reset of all steps after a constant segment. -/
namespace PalletLoading.Staggered
open Finset

variable {a b d t n N v c x y K z h : ℕ} {L : ℕ → ℕ}

theorem return_ready (room : n*d ≤ b) (low : y≤x) (high : x≤N)
    (slide : b ∣ x-y) (p : Front (t*b+N*a) a b (sky n v (d*a) L) c)
    (le : ∀ j, j<n → ∃ r≤t, L j=r*b+x*a) :
    Ready a b d t n N y (v+a*b) c := by
  intro R _ re
  have zx := Nat.mul_le_mul_right a low
  have zw := Nat.mul_le_mul_right a high
  have dv : b ∣ x*a-y*a := by
    rw [←Nat.sub_mul]
    exact dvd_mul_of_dvd_left slide _
  have bound : a ∣ t*b+N*a-(t*b+x*a) := by
    rw [Nat.add_sub_add_left]
    exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
  have full : b ∣ t*b+x*a-y*a := by
    rw [Nat.add_sub_assoc zx]
    exact dvd_add (dvd_mul_left _ _) dv
  refine reset p (u:=y*a) (w:=t*b+x*a) room (by omega) (by omega)
    (dvd_mul_left _ _) bound full ?_ ?_
  · intro j hj
    obtain ⟨r,h,e⟩ := le j hj
    have := Nat.mul_le_mul_right b h
    rw [e,Nat.add_sub_assoc zx]
    exact ⟨by omega,by omega,dvd_add (dvd_mul_left _ _) dv⟩
  · intro j hj
    obtain ⟨r,h,e⟩ := re j hj
    have := Nat.mul_le_mul_right b h
    rw [e,Nat.add_sub_cancel]
    exact ⟨by omega,by omega,dvd_mul_left _ _⟩

def turn (a t z : ℕ) := if z=0 then 0 else z*a/t+1

theorem turn_bounds (tp : 0<t) (zp : 0<z) :
    z*a < turn a t z*t ∧ turn a t z*t ≤ z*a+t := by
  have h := (Nat.div_lt_iff_lt_mul tp).mp (Nat.lt_succ_self (z*a/t))
  have l := Nat.div_mul_le_self (z*a) t
  unfold turn
  rw [if_neg zp.ne',Nat.succ_mul]
  rw [Nat.succ_mul] at h
  omega

theorem fresh (tp : 0<t) (ta : t<a) (side : b=d*a+1) (lim : z≤d) :
    ∃ x<b, x+z*b=turn a t z*t*d := by
  by_cases e : z=0
  · subst z
    exact ⟨0,by omega,by simp [turn]⟩
  obtain ⟨l,h⟩ := turn_bounds (a:=a) tp (show 0<z by omega)
  have lo := Nat.mul_le_mul_right d (show z*a+1 ≤ turn a t z*t from l)
  have hi := Nat.mul_le_mul_right d h
  rw [Nat.add_mul,one_mul] at lo
  rw [Nat.add_mul] at hi
  have dt := Nat.mul_le_mul_left d ta.le
  have e1 : z*b=z*a*d+z := by rw [side];ring
  rw [Nat.mul_comm t d] at hi
  refine ⟨turn a t z*t*d-z*b,by omega,by omega⟩

theorem turn_increasing {i : ℕ} (tp : 0<t) (ta : t<a) (lt : i<z) :
    turn a t i < turn a t z := by
  by_cases e : i=0
  · simp [turn,e,show z≠0 by omega]
  obtain ⟨_,u⟩ := turn_bounds (a:=a) tp (show 0<i by omega)
  obtain ⟨l,_⟩ := turn_bounds (a:=a) tp (show 0<z by omega)
  have o := Nat.mul_le_mul_right a (show i+1≤z from lt)
  rw [Nat.succ_mul] at o
  by_contra! bad
  have k := Nat.mul_le_mul_right t bad
  omega

theorem batch (np : 0<n) (wt : n≤t) (room : n*d≤b)
    (side : b=d*a+1) (start : Ready a b d t n N x v c)
    (hp : 0<h) (small : y≤x+h*t*d) (high : x+h*t*d≤N)
    (slide : b ∣ x+h*t*d-y) :
    Ready a b d t n N y (v+n*h*b+a*b) (c+n*h*t) := by
  have spec : Segment (n*h) t n (fun _ => h*t) := by
    refine ⟨Nat.mul_pos np hp,?_,?_,?_⟩
    · simp only [total,sum_const,card_range,smul_eq_mul,Nat.mul_assoc]
    · intro j _
      rw [Nat.mul_comm n h]
      exact Nat.mul_le_mul_left h wt
    exact fun _ _ => le_refl _
  have part : Block a b d (n*h) t n N x (fun _ => h*t) (fun _ => x+h*t*d) := by
    refine ⟨spec,np,side,?_,fun _ _ => le_refl _,fun _ _ => high,fun _ _ => le_refl _⟩
    exact fun _ _ => Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
  obtain ⟨e,L,p,_,sh,waste⟩ := part.fill start
  have ready := return_ready room small high slide p sh
  have mass : e=c+n*h*t := by
    simp only [total,sum_const,card_range,smul_eq_mul] at waste
    rw [side] at waste
    ring_nf at waste
    omega
  rw [mass] at ready
  exact ready

theorem returns (np : 0<n) (wt : n≤t) (ta : t<a) (room : n*d≤b)
    (side : b=d*a+1) (wide : 2≤K) (lim : z≤d) (budget : z≤h*(K-1)) :
    ∃ r≤h, ∃ x<b, x+z*b=turn a t z*t*d ∧
      Ready a b d t n (K*b) x (n*turn a t z*b+r*(a*b)) (n*turn a t z*t) := by
  have tp := lt_of_lt_of_le np wt
  have bp : 0<b := by omega
  induction h generalizing z with
  | zero =>
    have e : z=0 := by simpa using budget
    subst z
    refine ⟨0,le_refl _,0,bp,by simp [turn],?_⟩
    simpa [turn] using (initial (t:=t) (n:=n) (a:=a) (b:=b) (d:=d) (N:=K*b))
  | succ h ih =>
    by_cases ze : z=0
    · subst z
      refine ⟨0,Nat.zero_le _,0,bp,by simp [turn],?_⟩
      simpa [turn] using (initial (t:=t) (n:=n) (a:=a) (b:=b) (d:=d) (N:=K*b))
    rw [Nat.succ_mul] at budget
    let i := z-(K-1)
    have less : i<z := by unfold i;omega
    have cost : z-i≤K-1 := by unfold i;omega
    obtain ⟨r,hr,x,_,ex,ready⟩ := ih (z:=i) (by omega) (by unfold i;omega)
    obtain ⟨y,hy,ey⟩ := fresh tp ta side lim
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (turn_increasing tp ta less).le
    have pos : 0<u := by have := turn_increasing tp ta less;omega
    have back : x+u*t*d=y+(z-i)*b := by
      rw [hu,Nat.add_mul,Nat.add_mul] at ey
      have xx := Nat.mul_le_mul_right b less.le
      rw [Nat.sub_mul]
      omega
    have above : x+u*t*d ≤ K*b := by
      have le := Nat.mul_le_mul_right b cost
      rw [Nat.sub_mul K,one_mul] at le
      have := Nat.le_mul_of_pos_left b (show 0<K by omega)
      omega
    have slide : b ∣ x+u*t*d-y := by
      rw [back,Nat.add_sub_cancel_left]
      exact dvd_mul_left _ _
    have nxt := batch np wt room side ready pos (by omega : y ≤ x+u*t*d) above slide
    refine ⟨r+1,by omega,y,hy,ey,?_⟩
    rw [hu,show n*(turn a t i+u)*b+(r+1)*(a*b)=
         n*turn a t i*b+r*(a*b)+n*u*b+a*b by ring,
        show n*(turn a t i+u)*t=n*turn a t i*t+n*u*t by ring]
    exact nxt

#print axioms return_ready
#print axioms batch
#print axioms returns
end PalletLoading.Staggered
