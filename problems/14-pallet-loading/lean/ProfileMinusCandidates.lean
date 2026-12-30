import ProfileMinusCost
import ProfileCandidates

/-! Two candidates for R=mP−1. We use nonnegative upper bounds q
on the vertical counts. In the signed notation of the criterion the
corresponding index is −q. -/

namespace PalletLoading.Support.Sampling.Profile
open Finset Progression

variable {W H a b P R m k l q s δ T : ℕ}

def minimumCap (R l : ℕ) := need R l 0
def minimumTotal (R m l : ℕ) := need m (l+minimumCap R l) 0
def firstCap (H b R m l : ℕ) := min (H/b) (m*minimumTotal R m l-l)
def nextCap (H a δ s : ℕ) := need δ ((gained H a δ s+1)*a) H

private theorem amount (ha : 0<a) (hb : 0<b) (hp : 0<P)
    (u : Fin P → ℕ) (fit : ∀ i, u i≤H/b) :
    (∑ i, u i)*b+(∑ i, spare H a b (u i))*a ≤ P*H ∧
    P*H < (∑ i, u i)*b+(∑ i, spare H a b (u i))*a+P*a := by
  have slot (i : Fin P) :
      u i*b+spare H a b (u i)*a≤H ∧ H<u i*b+spare H a b (u i)*a+a := by
    have left := (Nat.le_div_iff_mul_le hb).mp (fit i)
    have lo := Nat.div_mul_le_self (H-u i*b) a
    have hi := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self ((H-u i*b)/a))
    rw [Nat.succ_mul] at hi
    unfold spare
    omega
  have low : (∑ i, (u i*b+spare H a b (u i)*a))≤∑ _ : Fin P, H :=
    sum_le_sum fun i _ => (slot i).1
  have high : (∑ _ : Fin P, H)<∑ i, (u i*b+spare H a b (u i)*a+a) :=
    sum_lt_sum (fun i _ => (slot i).2.le) ⟨⟨0,hp⟩,mem_univ _,(slot _).2⟩
  simp only [sum_add_distrib,← sum_mul,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at low high
  exact ⟨low,high⟩

private theorem long_move (d : OneLess W a b P R m) (p : 2≤P) (mult : 2≤m)
    (u : Fin P → ℕ) (fit : ∀ i, u i≤H/b)
    (room : k≤∑ i, spare H a b (u i))
    (enough : l+s≤m*T) (low : T≤P*s) (high : T≤∑ i, u i)
    (space : s≤H/b) (save : P≤m*((∑ i, u i)-T)) : Capped H a b P m k l s := by
  obtain ⟨v,valid,total⟩ := allocate (q:=0) (fun _ : Fin P => s)
    (fun _ => Nat.zero_le _) (N:=T) (by simp) (by simpa using low)
  have target : T*b+(P-1)*a≤(∑ i, u i)*b := by
    have g := d.saving p mult save
    have e : T*b+((∑ i, u i)-T)*b=(∑ i, u i)*b := by
      rw [← add_mul,Nat.add_sub_of_le high]
    exact (Nat.add_le_add_left g _).trans_eq e
  have old := (amount d.ha d.hb d.hp u fit).1
  have new := (amount d.ha d.hb d.hp v (fun i => (valid i).2.trans space)).2
  rw [total] at new
  have exactP : (P-1)*a+a=P*a := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel d.hp]
  refine ⟨space,v,fun i => (valid i).2,by rw [total]; exact enough,?_⟩
  apply le_of_not_gt
  intro bad
  have h := Nat.mul_le_mul_right a bad
  rw [Nat.succ_mul] at h
  have c := Nat.mul_le_mul_right a room
  omega

private theorem short_move (ha : 0<a) (hd : 0<δ) (le : s≤q) (gap : (q-s)*δ<a) :
    gained H a δ s=gained H a δ q ∨
      s<nextCap H a δ s ∧ nextCap H a δ s≤q ∧
        gained H a δ (nextCap H a δ s)=gained H a δ q := by
  rcases lt_or_eq_of_le (gained_mono H a δ le) with strict|same
  · right
    let f := gained H a δ s
    let r := nextCap H a δ s
    have high : H+s*δ < (f+1)*a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self f)
    have edge : gained H a δ q≤f+1 := by
      rw [Nat.sub_mul] at gap
      apply Nat.le_of_lt_succ
      rw [gained,Nat.div_lt_iff_lt_mul ha,Nat.succ_mul]
      omega
    have bound : r≤q := by
      have e : (f+1)*a≤H+q*δ := (Nat.le_div_iff_mul_le ha).mp strict
      apply (need_le hd).mpr
      rw [mul_comm δ q,add_comm (q*δ) H]
      exact e
    have cost : (f+1)*a≤δ*r+H := (need_le hd).mp (le_refl r)
    rw [mul_comm δ r,add_comm (r*δ) H] at cost
    have hit : f+1≤gained H a δ r := (Nat.le_div_iff_mul_le ha).mpr cost
    have low : s<r := by
      apply lt_of_not_ge
      intro bad
      have := Nat.mul_le_mul_right δ bad
      omega
    exact ⟨low,bound,le_antisymm (gained_mono H a δ bound) (edge.trans hit)⟩
  · exact Or.inl same

private theorem force (d : OneLess W a b P R m) (p : 2≤P) (mult : 2≤m)
    (lo : l≤R*q) (plan : Capped H a b P m k l q) :
    let s := firstCap H b R m l
    let δ := m*a-b
    let r := nextCap H a δ s
    Capped H a b P m k l s ∨ (r≤H/b ∧ r-s<P ∧ Capped H a b P m k l r) := by
  let C := minimumCap R l
  let T := minimumTotal R m l
  let s := firstCap H b R m l
  let δ := m*a-b
  let r := nextCap H a δ s
  have excess := d.excess
  have hd : 0<δ := Nat.sub_pos_of_lt excess.1
  have be : m*a=b+δ := (Nat.add_sub_of_le excess.1.le).symm
  have old := plan
  obtain ⟨bound,u,cap,room,left⟩ := plan
  have cq : C≤q := (need_le d.hr).mpr (by simpa using lo)
  have base : l+C≤m*T := by simpa using (need_le d.hm).mp (le_refl T)
  have size : s=min (H/b) (m*T-l) := rfl
  have cs : C≤s := by
    rw [size]
    exact le_min (cq.trans bound) (by omega)
  have high : T≤∑ i, u i := (need_le d.hm).mpr (by rw [add_zero]; omega)
  have enough : l+s≤m*T := by omega
  have fit : s≤H/b := min_le_left _ _
  have available (v : ℕ) (h : C≤v) : l+v≤m*(P*v) := by
    have e := (need_le d.hr).mp h
    rw [add_zero] at e
    rw [← mul_assoc,← d.rem,add_mul,one_mul]
    omega
  have target : T≤P*s := (need_le d.hm).mpr (by
    rw [add_zero]
    exact (Nat.add_le_add_left cs _).trans (available s cs))
  rcases le_or_gt q s with le|lt
  · exact Or.inl ⟨fit,u,fun i => (cap i).trans le,enough.trans (Nat.mul_le_mul_left m high),left⟩
  rcases le_or_gt P (q-s) with far|near
  · have save : P≤m*((∑ i, u i)-T) := by
      rw [Nat.mul_sub]
      omega
    exact Or.inl (long_move d p mult u (fun i => (cap i).trans bound) left
      enough target high fit save)
  have gap : (q-s)*δ<a := (Nat.mul_le_mul_right δ (show q-s≤P-1 by omega)).trans_lt excess.2
  rcases short_move (H:=H) d.ha hd lt.le gap with eq|⟨up,down,eq⟩
  · exact Or.inl (old.tighten d.ha d.hb be lt.le eq (available s cs))
  · exact Or.inr ⟨down.trans bound,(Nat.sub_le_sub_right down s).trans_lt near,
      old.tighten d.ha d.hb be down eq (available r (cs.trans up.le))⟩

/-- The first cap is the opposite of the first signed index.
The only possible second cap begins the next floor interval. -/
theorem OneLess.two_candidates (d : OneLess W a b P R m) (p : 2≤P) (mult : 2≤m) :
    RealSplit W H a b k l ↔
      let s := firstCap H b R m l
      let δ := m*a-b
      let r := nextCap H a δ s
      Capped H a b P m k l s ∨ (r≤H/b ∧ r-s<P ∧ Capped H a b P m k l r) := by
  constructor
  · intro pack
    obtain ⟨q,h,plan⟩ := d.capped.mp pack
    exact force d p mult h plan
  · rintro (plan|⟨_,_,plan⟩)
    all_goals
      obtain ⟨bound,u,cap,room,left⟩ := plan
      apply d.exact.mpr
      obtain ⟨v,g,total⟩ := allocate (q:=0) (fun i => spare H a b (u i))
        (fun _ => Nat.zero_le _) (by simp) left
      refine ⟨u,v,?_,total,fun i => (Nat.add_le_add_left (cap i) _).trans room⟩
      intro i
      have hi := (Nat.le_div_iff_mul_le d.hb).mp ((cap i).trans bound)
      have low := (Nat.le_div_iff_mul_le d.ha).mp (g i).2
      omega

/-- Four strips at cap two have only four horizontal slots.
The alternative cap three permits five. -/
theorem second_cap_needed : firstCap 21 7 7 2 14=2 ∧ nextCap 21 4 1 2=3 ∧
    ¬Capped 21 4 7 4 2 5 14 2 ∧ RealSplit 28 21 4 7 5 14 := by
  have d : OneLess 28 4 7 4 7 2 := by
    refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,rfl⟩
    intro i j fit
    omega
  refine ⟨by decide,by decide,?_,?_⟩
  · rintro ⟨_,u,cap,mass,room⟩
    rw [Fin.sum_univ_four] at mass room
    have a := cap 0
    have b := cap 1
    have c := cap 2
    have d := cap 3
    have x : u 0=2 := by omega
    have y : u 1=2 := by omega
    have z : u 2=2 := by omega
    have w : u 3=2 := by omega
    rw [x,y,z,w] at room
    exact (by decide : ¬5≤spare 21 4 7 2+spare 21 4 7 2+spare 21 4 7 2+spare 21 4 7 2) room
  · apply d.capped.mpr
    let u (i : Fin 4) : ℕ := if i.val=0 then 0 else 3
    refine ⟨3,by decide,by decide,u,?_,?_,?_⟩
    · intro i
      unfold u
      split <;> decide
    · simp [Fin.sum_univ_succ,u]
    · simp [Fin.sum_univ_succ,u,spare]

#print axioms OneLess.two_candidates
#print axioms second_cap_needed
end PalletLoading.Support.Sampling.Profile
