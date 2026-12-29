import KernelChange

/-! Verify the side change using four small integers. For one long
side the four integers can all be zero. Otherwise they are the two
endpoints of a Farey interval, checked by integer arithmetic. -/

namespace PalletLoading.Waste
open Farey

structure Gap where
  l : ℤ
  q : ℤ
  h : ℤ
  r : ℤ
  deriving Repr, DecidableEq

def inv (a b : ℕ) := a.gcdB b % (a:ℤ)
def partner (a b : ℕ) := -a.gcdA b - (a.gcdB b / (a:ℤ))*b

structure Target where
  c : ℕ
  d : ℕ
  C : ℤ
  D : ℤ
  deriving Repr, DecidableEq

def Gap.Valid (z : Gap) (K a b : ℕ) : Prop :=
  0≤z.l ∧ z.l≤2*K ∧ 0≤z.q ∧ z.q≤2*K ∧ 0≤z.h ∧ z.h≤2*K ∧ 0≤z.r ∧ z.r≤2*K ∧
  (a≤2*K ∨
    (0<z.q ∧ 0<z.r ∧ z.h*z.q-z.l*z.r=1 ∧ (a:ℤ)*z.l<inv a b*z.q ∧
     inv a b*z.r<(a:ℤ)*z.h ∧ 2*(K:ℤ)<z.q+z.r))

instance (z : Gap) (K a b : ℕ) : Decidable (z.Valid K a b) := by
  unfold Gap.Valid
  infer_instance

def Gap.target (z : Gap) (K a b : ℕ) : Target :=
  if a≤2*K then
    let t := ((b:ℤ)-(2*K+1))/(a:ℤ)
    ⟨a,((b:ℤ)-t*a).toNat,inv a b,partner a b-t*inv a b⟩
  else
    ⟨(z.q+z.r).toNat,(2*z.q+z.r).toNat,z.l+z.h,2*z.l+z.h⟩

variable {K a b : ℕ} {z : Gap}

theorem inverse (cop : Nat.Coprime a b) :
    inv a b*b-partner a b*a=1 := by
  have e : (a:ℤ)*a.gcdA b+(b:ℤ)*a.gcdB b=1 := by
    rw [← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one]
    rfl
  unfold inv partner
  rw [Int.emod_def]
  linarith only [e]

theorem valid_gap (hk : 0<K) (cop : Nat.Coprime a b) : ∃ z : Gap, z.Valid K a b := by
  rcases le_or_gt a (2*K) with small|big
  · exact ⟨⟨0,0,0,0⟩,by unfold Gap.Valid; dsimp; omega⟩
  obtain ⟨l,q,h,r,u,v⟩ := obtain_window (show 0<2*(K:ℤ) by omega)
    (by omega) (inverse cop)
  obtain ⟨qp,rp,qb,rb,det,lo,hi⟩ := u
  have ha : 0<(a:ℤ) := by omega
  have hp : 0<h := pos_of_mul_pos_right
    ((mul_nonneg (Int.emod_nonneg (a.gcdB b) ha.ne') rp.le).trans_lt hi) ha.le
  have low : 0≤l := by
    by_contra bad
    have x := mul_le_mul_of_nonneg_right (show l≤ -1 by omega) rp.le
    have y := mul_pos hp qp
    rw [neg_one_mul] at x
    omega
  have top : l<q := by
    have f : inv a b<(a:ℤ) := Int.emod_lt_of_pos _ ha
    exact lt_of_mul_lt_mul_left (lo.trans (mul_lt_mul_of_pos_right f qp)) ha.le
  have high : h≤r := by
    by_contra bad
    have x := mul_le_mul_of_nonneg_right (show r+1≤h by omega) qp.le
    have y := mul_le_mul_of_nonneg_right (show l+1≤q by omega) rp.le
    rw [add_mul,one_mul] at x y
    linarith only [x,y,det,qp,rp]
  refine ⟨⟨l,q,h,r⟩,?_⟩
  unfold Gap.Valid
  dsimp only
  exact ⟨low,by omega,qp.le,qb,hp.le,by omega,rp.le,rb,Or.inr ⟨qp,rp,det,lo,hi,v⟩⟩

/-- An accepted gap supplies all arithmetic hypotheses of the
bidirectional geometric transfer. -/
theorem Gap.link (ha : 0<a) (big : 2*K<b) (cop : Nat.Coprime a b)
    (ok : z.Valid K a b) :
    let t := z.target K a b
    Link K a b t.c t.d (inv a b) (partner a b) t.C t.D ∧
    t.c<t.d ∧ 2*K<t.d ∧ t.d≤6*K ∧ (t.c=a ∨ 2*K<a) := by
  have det := inverse cop
  have pa : 0<(a:ℤ) := by omega
  have pb : 2*(K:ℤ)<b := by omega
  unfold target
  split
  · rename_i tiny
    let t := ((b:ℤ)-(2*K+1))/(a:ℤ)
    let d := (b:ℤ)-t*a
    have lo := (Int.le_ediv_iff_mul_le pa).mp (le_refl t)
    have hi := (Int.ediv_lt_iff_lt_mul pa).mp
      (show ((b:ℤ)-(2*K+1))/(a:ℤ)<t+1 by omega)
    rw [add_mul,one_mul] at hi
    have low : 2*(K:ℤ)<d := by unfold d; omega
    have high : d≤6*(K:ℤ) := by unfold d; omega
    have id : inv a b*d-(partner a b-t*inv a b)*a=1 := by unfold d; linarith only [det]
    have yes : Agree K (inv a b) a (inv a b) a := fun _ _ _ _ => Iff.rfl
    have adj := yes.adjacent pa pa pb low det id
    have eq : (d.toNat:ℤ)=d := Int.toNat_of_nonneg (by omega)
    dsimp only
    change Link K a b a d.toNat _ _ _ _ ∧ a<d.toNat ∧ 2*K<d.toNat ∧
      d.toNat≤6*K ∧ (a=a ∨ 2*K<a)
    refine ⟨⟨ha,by omega,ha,by omega,det,?_,yes,?_⟩,by omega,by omega,by omega,Or.inl rfl⟩
    · rwa [eq]
    · rwa [eq]
  · rename_i large
    obtain ⟨_,_,_,qb,_,_,_,rb,choice⟩ := ok
    obtain ⟨qp,rp,id,lo,hi,endpoints⟩ := choice.resolve_left large
    have gap : Window (2*(K:ℤ)) (inv a b) a z.l z.q z.h z.r :=
      ⟨qp,rp,qb,rb,id,lo,hi⟩
    have yes := gap.agree endpoints
    have nd : (z.l+z.h)*(2*z.q+z.r)-(2*z.l+z.h)*(z.q+z.r)=1 := by
      linarith only [id]
    have adj := yes.adjacent pa (by omega) pb (by omega) det nd
    have eq : ((z.q+z.r).toNat:ℤ)=z.q+z.r := Int.toNat_of_nonneg (by omega)
    have eq' : ((2*z.q+z.r).toNat:ℤ)=2*z.q+z.r := Int.toNat_of_nonneg (by omega)
    dsimp only
    refine ⟨⟨ha,by omega,by omega,by omega,det,?_,?_,?_⟩,by omega,by omega,by omega,
      Or.inr (by omega)⟩
    · rwa [eq,eq']
    · rwa [eq]
    · rwa [eq']

#print axioms inverse
#print axioms valid_gap
#print axioms Gap.link
end PalletLoading.Waste
