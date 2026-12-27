import GridFloors
import Mathlib.Tactic.Linarith

/-! The final segment when there are two periods of width. -/

namespace PalletLoading.Staggered
variable {a s t p m q h z K : ℕ}

private theorem tall_tail (ta : t+q<a) (sa : s+q<a)
    (big : a<2*t) (small : s*t≤3*q*a) : s+2*t ≤ 2*a+2*q := by
  have ap : 0<a := by omega
  by_cases u : a ≤ 5*q
  · omega
  by_cases v : 3*a≤4*t
  · have b := Nat.mul_le_mul_left s v
    have e : s≤4*q := by
      apply le_of_mul_le_mul_right _ ap
      nlinarith only [b,small]
    omega
  by_cases e : 2*a≤3*t
  · have b := Nat.mul_le_mul_left s e
    have l : 2*s ≤ 9*q := by
      apply le_of_mul_le_mul_right _ ap
      nlinarith only [b,small]
    omega
  have b := Nat.mul_le_mul_left s big.le
  have l : s≤6*q := by
    apply le_of_mul_le_mul_right _ ap
    nlinarith only [b,small]
  omega

theorem last_two (tp : 0<t) (ta : t+q<a) (sa : s+q<a)
    (thin : p<q) (area : s*t=(2*q+p)*a+q) (defh : h=a/t+1) :
    s+h*t≤2*a+1+q*h := by
  by_cases e : a<2*t
  · have lt : a/t<2 := (Nat.div_lt_iff_lt_mul tp).2 e
    have lb : 1≤a/t := (Nat.le_div_iff_mul_le tp).2 (by rw [one_mul];omega)
    have top : s*t≤3*q*a := by
      have up := Nat.mul_le_mul_right a (show 2*q+p+1≤3*q by omega)
      rw [Nat.succ_mul] at up
      omega
    have c := tall_tail ta sa e top
    rw [show h=2 by omega,Nat.mul_comm q]
    omega
  have g := Nat.mul_lt_mul_of_pos_right (show s<a by omega) tp
  have tlo : 2*q+p < t := by
    by_contra! x
    have k := Nat.mul_le_mul_right a x
    rw [Nat.mul_comm t] at k
    omega
  have up : h*t ≤ a+t := by
    rw [defh,Nat.succ_mul]
    have := Nat.div_mul_le_self a t
    omega
  obtain ⟨f,hf⟩ := Nat.exists_eq_add_of_le (show h*t ≤ 2*a+1 by omega)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show q≤t by omega)
  have l : p*a ≤ r*f := by
    have high := Nat.mul_le_mul (show 2*p≤r by omega) (show a≤2*f by omega)
    nlinarith only [high]
  have hi : s≤f+q*h := by
    apply le_of_mul_le_mul_right _ tp
    calc
      s*t = p*a+q*(h*t+f) := by rw [← hf,area];ring
      _ ≤ r*f+q*(h*t+f) := Nat.add_le_add_right l _
      _ = (f+q*h)*t := by rw [hr];ring
  omega

theorem tail_size (tp : 0<t) (qp : 0<q) (qm : q≤m)
    (ta : t+q<a) (sa : s+q<a) (area : s*t=m*a+q)
    (wide : 2≤K) (budget : z≤(K-1)*(K-1))
    (earlier : z=0 ∨ q*(K-1+z)<m)
    (hh : h=if z=0 then 0 else z*a/t+1) :
    s+h*t≤m/q*a+1+q*h := by
  by_cases ze : z=0
  · have m1 : 1≤m/q := (Nat.le_div_iff_mul_le qp).2 (by simpa)
    have lo := Nat.le_mul_of_pos_left a m1
    rw [if_pos ze] at hh
    rw [hh,zero_mul,Nat.mul_zero]
    omega
  rw [if_neg ze] at hh
  have base := earlier.resolve_left ze
  have lo : K-1+z≤m/q := (Nat.le_div_iff_mul_le qp).2 (by rw [Nat.mul_comm];exact base.le)
  by_cases v : z+2≤m/q
  · have lt := Nat.mul_le_mul_right a v
    have k := Nat.div_mul_le_self (z*a) t
    rw [Nat.add_mul] at lt
    rw [hh,Nat.succ_mul]
    omega
  have ke : K=2 := by omega
  rw [ke] at budget
  have zo : z=1 := by omega
  have mo : m/q=2 := by omega
  rw [zo,one_mul] at hh
  have part := Nat.mod_lt m qp
  have eq := Nat.div_add_mod m q
  rw [mo,Nat.mul_comm q 2] at eq
  rw [mo]
  exact last_two tp ta sa part (by rw [eq,area]) hh

#print axioms last_two
#print axioms tail_size
end PalletLoading.Staggered
