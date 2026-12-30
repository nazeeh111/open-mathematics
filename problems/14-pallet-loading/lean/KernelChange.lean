import KernelFarey
import KernelWalls
import Mathlib.Data.Int.GCD

/-! A decision-preserving change of both tile sides with positive
waste. No packing or unknown orientation counts enter the choice of
moduli. These results establish existence and arithmetic correctness.
They do not assert a time bound for computing the Farey interval. -/

namespace PalletLoading.Waste
open Lines

variable {W H a b c d K n : ℕ} {A B C D : ℤ}

private theorem primitive (det : C*d-D*c=1) : Nat.Coprime c d := by
  let g := Nat.gcd c d
  obtain ⟨x,hx⟩ := Nat.gcd_dvd_left c d
  obtain ⟨y,hy⟩ := Nat.gcd_dvd_right c d
  have e : (g:ℤ)*(C*y-D*x)=1 := by
    change c=g*x at hx
    change d=g*y at hy
    calc
      _ = C*(g*y)-D*(g*x : ℤ) := by ring
      _ = _ := by rw [← Nat.cast_mul,← Nat.cast_mul,← hx,← hy]; exact det
  have h : g ∣ 1 := by
    have div : (g:ℤ)∣1 := ⟨_,e.symm⟩
    exact_mod_cast div
  exact Nat.dvd_one.mp h

theorem side_link (hk : 0<K) (ha : 0<a) (ab : a<b) (big : 2*K<b)
    (cop : Nat.Coprime a b) :
    ∃ c d : ℕ, ∃ A B C D : ℤ, Link K a b c d A B C D ∧ c<d ∧
      2*K<d ∧ d≤6*K ∧ c≤a ∧ d≤b ∧ (c=a ∨ 2*K<a) ∧ Nat.Coprime c d := by
  let A := a.gcdB b
  let B := -a.gcdA b
  have det : A*b-B*a=1 := by
    have e : (a:ℤ)*a.gcdA b+(b:ℤ)*a.gcdB b=1 := by
      rw [← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one]
      rfl
    unfold A B
    linarith only [e]
  obtain ⟨c,d,C,D,pos,ord,lo,hi,sm,sm',keep,e,p,q⟩ :=
    Farey.choose (show 0<(K:ℤ) by omega) (by omega) (by omega) (by omega) det
  have eq := Int.toNat_of_nonneg pos.le
  have eq' := Int.toNat_of_nonneg (pos.trans ord).le
  have id : C*(d.toNat:ℤ)-D*(c.toNat:ℤ)=1 := by rw [eq,eq',e]
  refine ⟨c.toNat,d.toNat,A,B,C,D,⟨ha,by omega,by omega,by omega,det,id,?_,?_⟩,
    by omega,by omega,by omega,by omega,by omega,by omega,primitive id⟩
  · rwa [eq]
  · rwa [eq']

/-- Either the two modular bounds fail and exclude a packing, or
both tile sides can be bounded by six times the normalized waste.
The target count is positive and its waste is exactly the same. -/
theorem change (hk : 0<K) (ha : 0<a) (ab : a≤b) (cop : Nat.Coprime a b)
    (hn : 0<n) (area : W*H=n*(a*b)+K)
    (first : bar W H a≤K) (second : bar W H b≤K) :
    ∃ L M c d t : ℕ, 0<L ∧ 0<M ∧ 0<c ∧ c≤d ∧ d≤6*K ∧ c≤a ∧ d≤b ∧
      Nat.Coprime c d ∧ 0<t ∧ L*M=t*(c*d)+K ∧
      (RealPacks W H a b n ↔ RealPacks L M c d t) := by
  rcases le_or_gt b (2*K) with tiny|big
  · have excess : 0<W*H := by omega
    have wp : 0<W := by by_contra! bad; rw [show W=0 by omega,zero_mul] at excess; omega
    have hp : 0<H := by by_contra! bad; rw [show H=0 by omega,mul_zero] at excess; omega
    exact ⟨W,H,a,b,n,wp,hp,ha,ab,by omega,le_rfl,le_rfl,cop,hn,area,Iff.rfl⟩
  have strict : a<b := by
    by_contra bad
    have eq : a=b := by omega
    have one := cop.gcd_eq_one
    rw [eq,Nat.gcd_self] at one
    omega
  obtain ⟨c,d,A,B,C,D,p,lt,lo,hi,sm,sm',keep,coprime⟩ := side_link hk ha strict big cop
  obtain ⟨L,M,t,lp,mp,tp,x,y,target⟩ := p.walls big lo keep hk hn area first second
  exact ⟨L,M,c,d,t,lp,mp,p.hc,lt.le,hi,sm,sm',coprime,tp,target,
    p.equivalent hk x y area target⟩

#print axioms side_link
#print axioms change
end PalletLoading.Waste
