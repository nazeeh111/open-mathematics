import ProfileHull
import ProfileMinusCandidates

/-! From the list tests to planar support inequalities. For a lower
bound q subtract q from every vertical count and qb from the height.
An upper bound q is retained as a coordinate constraint. -/

namespace PalletLoading.Support.Sampling.Profile
open Finset Progression

variable {W H a b P R m k l U X q : ℕ}

theorem Three.Mix.expand (mix : Three.Mix H a b U P X k 1) :
    ∃ u v : Fin P → ℕ, (∀ i, Three.Valid H a b U (u i,v i)) ∧
      (∑ i, u i)=X ∧ (∑ i, v i)=k := by
  obtain ⟨A,B,C,p,t,r,va,vb,vc,sum,hx,hy⟩ := mix
  rw [mul_one] at sum
  rw [one_mul] at hx hy
  let I := (Fin p ⊕ Fin t) ⊕ Fin r
  have amount : Fintype.card I=P := by simp [I,sum]
  let e := (Fintype.equivFinOfCardEq amount).symm
  let f : I → ℕ × ℕ := Sum.elim (Sum.elim (fun _ => A) (fun _ => B)) (fun _ => C)
  have ok (i : I) : Three.Valid H a b U (f i) := by
    rcases i with (i|i)|i
    · exact va
    · exact vb
    · exact vc
  refine ⟨fun i => (f (e i)).1,fun i => (f (e i)).2,fun i => ok (e i),?_,?_⟩
  · apply (e.sum_comp (fun i => (f i).1)).trans
    simpa [I,f,Fintype.sum_sum_type] using hx
  · apply (e.sum_comp (fun i => (f i).2)).trans
    simpa [I,f,Fintype.sum_sum_type] using hy

/-- X vertical levels and k horizontal rows can be assigned to P
lists exactly when the two totals satisfy the support inequalities.
Allowing spare room on both coordinates gives the same test. -/
theorem Three.hull_iff (ha : 0<a) (hp : 0<P) :
    Three.Hull H a b U P X k ↔
      ∃ u : Fin P → ℕ, (∀ i, u i≤U ∧ u i*b≤H) ∧
        X≤∑ i, u i ∧ k≤∑ i, spare H a b (u i) := by
  constructor
  · intro h
    obtain ⟨u,v,ok,hx,hy⟩ := (h.integral ha hp).expand
    refine ⟨u,fun i => ⟨(ok i).1,(Nat.le_add_right _ _).trans (ok i).2⟩,hx.ge,?_⟩
    rw [← hy]
    apply sum_le_sum
    intro i _
    have fit : u i*b+v i*a≤H := (ok i).2
    unfold spare
    rw [Nat.le_div_iff_mul_le ha]
    omega
  · rintro ⟨u,fit,x,y⟩
    obtain ⟨z,left,exactX⟩ := allocate (q:=0) u (fun _ => Nat.zero_le _) (by simp) x
    obtain ⟨v,right,exactY⟩ := allocate (q:=0) (fun i => spare H a b (u i))
      (fun _ => Nat.zero_le _) (by simp) y
    have valid (i) : Three.Valid H a b U (z i,v i) := by
      refine ⟨(left i).2.trans (fit i).1,?_⟩
      change z i*b+v i*a≤H
      have c := (Nat.le_div_iff_mul_le ha).mp (right i).2
      have d := (fit i).2
      have := Nat.mul_le_mul_right b (left i).2
      omega
    rw [← exactX,← exactY]
    exact (Three.from_profiles ha hp z v valid).hull

def LowerHull (H a b P m k l q : ℕ) :=
  q≤H/b ∧ Three.Hull (H-q*b) a b (H-q*b) P (need m l q-P*q) k

def UpperHull (H a b P m k l q : ℕ) :=
  q≤H/b ∧ Three.Hull H a b q P (need m (l+q) 0) k

theorem capped_hull (ha : 0<a) (hb : 0<b) (hp : 0<P) (hm : 0<m) :
    Capped H a b P m k l q ↔ UpperHull H a b P m k l q := by
  rw [Capped,UpperHull,Three.hull_iff ha hp]
  apply and_congr_right
  intro cap
  refine exists_congr fun u => ?_
  rw [need_le hm,add_zero]
  constructor
  · rintro ⟨le,rest⟩
    exact ⟨fun i => ⟨le i,(Nat.le_div_iff_mul_le hb).mp ((le i).trans cap)⟩,rest⟩
  · exact fun ⟨le,rest⟩ => ⟨fun i => (le i).1,rest⟩

theorem supply_hull (ha : 0<a) (hb : 0<b) (hp : 0<P) (hm : 0<m) :
    Supply H a b P m k l q ↔ LowerHull H a b P m k l q := by
  rw [LowerHull,Three.hull_iff ha hp]
  have slots (u : Fin P → ℕ) :
      (∑ i, spare H a b (q+u i))=∑ i, spare (H-q*b) a b (u i) := by
    refine sum_congr rfl fun i _ => ?_
    rw [spare,spare,add_mul,Nat.sub_sub]
  have total (u : Fin P → ℕ) :
      l≤m*(∑ i, (q+u i))+q ↔ need m l q-P*q≤∑ i, u i := by
    rw [← need_le hm,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
    omega
  constructor
  · rintro ⟨u,bounds,room,left⟩
    let z (i) := u i-q
    have e : u=fun i => q+z i := funext fun i => (Nat.add_sub_of_le (bounds i).1).symm
    rw [e,total] at room
    rw [e,slots] at left
    have h := bounds ⟨0,hp⟩
    refine ⟨h.1.trans h.2,z,?_,room,left⟩
    intro i
    have f := (Nat.le_div_iff_mul_le hb).mp (bounds i).2
    rw [e] at f
    dsimp only at f
    rw [add_mul] at f
    have := Nat.le_mul_of_pos_right (z i) hb
    omega
  · rintro ⟨height,u,fit,room,left⟩
    refine ⟨fun i => q+u i,?_,(total u).mpr room,(slots u).symm ▸ left⟩
    intro i
    refine ⟨Nat.le_add_right _ _,(Nat.le_div_iff_mul_le hb).mpr ?_⟩
    rw [add_mul]
    have := (Nat.le_div_iff_mul_le hb).mp height
    have h := (fit i).2
    omega

#print axioms Three.Mix.expand
#print axioms Three.hull_iff
#print axioms capped_hull
#print axioms supply_hull
end PalletLoading.Support.Sampling.Profile
