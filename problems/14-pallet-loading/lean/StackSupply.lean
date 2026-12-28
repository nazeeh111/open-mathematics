import GridFloors
import Mathlib.Tactic.Linarith

/-! The numerical conditions for building a table. All divisions here
are on the original parameters, before constructing any rows. -/
namespace PalletLoading.Staggered.Stacks

structure Request (a b h d x t K m E : ℕ) : Prop where
  ap : 0<a
  ab : a<b
  hp : 2≤h
  side : h*b=d*a+1
  pos : 0<x
  room : h*x<a
  small : t<a
  periods : 0<K
  loss : 0<E
  eqn : x*t=m*a+E
  budget : m≤E*K
  bars : x*(t*b%a)≤E*b

variable {a b d h x t K m E w q n i j : ℕ}

theorem balance_residue (ap : 0<a) (hp : 0<h) (ta : t<a) (side : h*b=d*a+1) :
    ∃ w<h, t*d=h*(t*b/a)+w ∧ h*(t*b%a)=t+w*a := by
  have bf := Nat.div_add_mod (t*b) a
  have hh : h*(t*b)=t*(d*a+1) := by rw [← side];ring
  have ar : t*(d*a)+t = h*(t*b/a)*a+h*(t*b%a) := by
    calc
      _ = h*(t*b) := by rw [hh];ring
      _ = _ := by
        conv_lhs => rw [←bf]
        ring
  have lo : h*(t*b/a) ≤ t*d := by
    by_contra! bad
    have := Nat.mul_le_mul_right a (Nat.succ_le_of_lt bad)
    rw [Nat.succ_mul,Nat.mul_assoc] at this
    omega
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le lo
  have rest : h*(t*b%a)=t+w*a := by
    rw [← Nat.mul_assoc t,hw,Nat.add_mul] at ar
    omega
  refine ⟨w,?_,hw,rest⟩
  apply lt_of_mul_lt_mul_right _ (show 0≤a by omega)
  have := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt (t*b) ap) hp
  omega

namespace Request
variable (r : Request a b h d x t K m E)
include r

theorem hd : h<d := by
  have hi := Nat.mul_le_mul_left h r.ab
  rw [Nat.mul_succ,r.side] at hi
  have hp := r.hp
  apply lt_of_mul_lt_mul_right _ (show 0≤a by omega)
  omega

theorem short : m<x := by
  have := Nat.mul_lt_mul_of_pos_left r.small r.pos
  rw [r.eqn] at this
  apply lt_of_mul_lt_mul_right _ (show 0≤a by omega)
  omega

theorem slack : ∃ w<h, ∃ q, t*d=h*(t*b/a)+w ∧ E*d=m+x*w+h*q := by
  have hp := r.hp
  obtain ⟨w,wh,wt,_⟩ := balance_residue r.ap (by omega : 0<h) r.small r.side
  have lo : m*b≤x*(t*b/a) := by
    apply le_of_mul_le_mul_right _ r.ap
    have ar := congrArg (fun z => z*b) r.eqn
    have div := congrArg (fun z => x*z) (Nat.div_add_mod (t*b) a)
    dsimp only at ar div
    nlinarith only [ar,div,r.bars]
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le lo
  refine ⟨w,wh,q,wt,?_⟩
  have lhs : m*(d*a+1)+h*q+x*w=m*a*d+E*d := by
    calc
      _ = h*(m*b+q)+x*w := by rw [←r.side];ring
      _ = x*t*d := by rw [←hq,Nat.mul_assoc x t,wt];ring
      _ = m*a*d+E*d := by rw [r.eqn,Nat.add_mul]
  nlinarith only [lhs]

theorem capacity : m≤E*d := by
  obtain ⟨_,_,_,_,eq⟩ := r.slack
  omega

theorem split (big : E<m) :
    ∃ n, 0<n ∧ n≤E ∧ n≤m ∧ m≤n*d ∧ m≤n*K ∧ 2*n≤m+1 := by
  have kp := r.periods
  have hd2 : 2≤d := le_trans r.hp r.hd.le
  have k2 : 2≤K := by
    by_contra! f
    have cap := r.budget
    rw [show K=1 by omega,mul_one] at cap
    omega
  let n := min E ((m+1)/2)
  have fit (v : ℕ) (lo : 2≤v) (cap : m≤E*v) : m≤n*v := by
    by_cases eq : n=E
    · rwa [eq]
    have lb := Nat.mul_le_mul_left n lo
    dsimp [n] at *
    omega
  have ep := r.loss
  exact ⟨n,by dsimp [n];omega,min_le_left _ _,by dsimp [n];omega,
         fit d hd2 r.capacity,fit K k2 r.budget,by dsimp [n];omega⟩

end Request

theorem two_before_last (size : 2*n≤m+1) (jj : j+1<n) : 2≤loadAt m n j := by
  have pos : 0<n := by omega
  have m1 : 1≤m/n := (Nat.le_div_iff_mul_le pos).2 (by rw [one_mul];omega)
  unfold loadAt
  by_cases h : 2≤m/n
  · omega
  have div := Nat.div_add_mod m n
  rw [show m/n=1 by omega,mul_one] at div
  rw [if_pos (show j<m%n by omega)]
  omega

#print axioms Request.slack
#print axioms Request.split
#print axioms two_before_last
end PalletLoading.Staggered.Stacks
