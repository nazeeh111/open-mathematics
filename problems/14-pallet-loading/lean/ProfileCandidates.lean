import ProfileEconomy

/-!
The number of removed full layers can be large. Two explicit integer
indices suffice. We work with the number of remaining horizontal slots,
so each floor interval has a simple upper endpoint.
-/

namespace PalletLoading.Support.Sampling.Profile
open Finset Progression

variable {W H a b P R m k l q s Q T δ : ℕ}

def need (m l Q : ℕ) := (l-Q+(m-1))/m
def primary (R m l : ℕ) := l-m*need m l (l/R)
def secondary (H a δ s : ℕ) := (H-(level H a δ s+1)*a)/δ

theorem need_le (hm : 0<m) : need m l Q≤T ↔ l≤m*T+Q := by
  unfold need
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hm,Nat.succ_mul,mul_comm T m]
  omega

private theorem limits (hm : 0<m) (base : R=m*P+1) :
    let t := need m l (l/R)
    let s := primary R m l
    s≤l/R ∧ P*s≤t ∧ l≤m*t+s := by
  let Q := l/R
  let T := need m l Q
  let s := primary R m l
  have cap : l≤m*T+Q := (need_le hm).mp le_rfl
  have eq : s=l-m*T := rfl
  have le : s≤Q := Nat.sub_le_iff_le_add.mpr (cap.trans_eq (add_comm _ _))
  have cost : m*(P*Q)+Q≤l := by
    have h : Q*R≤l := Nat.div_mul_le_self l R
    rw [show Q*R=m*(P*Q)+Q by rw [base]; ring] at h
    exact h
  have lower : P*Q≤T := Nat.le_of_mul_le_mul_left (by omega : m*(P*Q)≤m*T) hm
  exact ⟨le,(Nat.mul_le_mul_left P le).trans lower,by change l≤m*T+s; omega⟩

private theorem nearby (ha : 0<a) (hd : 0<δ) (le : q≤s) (gap : (s-q)*δ<a) :
    level H a δ s=level H a δ q ∨
      (q≤secondary H a δ s ∧ secondary H a δ s<s ∧
       level H a δ (secondary H a δ s)=level H a δ q ∧ level H a δ s<H/a) := by
  rcases lt_or_eq_of_le (level_mono H a δ le) with strict|same
  · right
    let f := level H a δ s
    let r := secondary H a δ s
    have enough : (f+1)*a≤H-q*δ := (Nat.le_div_iff_mul_le ha).mp strict
    have low : H-s*δ<(f+1)*a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self f)
    have edge : level H a δ q≤f+1 := by
      have u := Nat.mul_le_mul_right δ le
      rw [Nat.sub_mul] at gap
      apply Nat.le_of_lt_succ
      rw [level,Nat.div_lt_iff_lt_mul ha,Nat.succ_mul]
      omega
    have cap : q≤r := (Nat.le_div_iff_mul_le hd).mpr
      (show q*δ≤H-(f+1)*a by
        have pos : 0<(f+1)*a := Nat.mul_pos (Nat.succ_pos _) ha
        omega)
    have h : r*δ≤H-(f+1)*a := Nat.div_mul_le_self _ _
    have hi : r<s := by
      apply lt_of_not_ge
      intro bad
      have := Nat.mul_le_mul_right δ bad
      omega
    have here : f+1≤level H a δ r := (Nat.le_div_iff_mul_le ha).mpr
      (show (f+1)*a≤H-r*δ by omega)
    have rate : level H a δ q≤H/a := Nat.div_le_div_right (Nat.sub_le _ _)
    exact ⟨cap,hi,le_antisymm (level_mono H a δ cap) (edge.trans here),strict.trans_le rate⟩
  · exact Or.inl same

/-- A sufficiently large change pays for the floor losses. A small
change can cross only one floor threshold, whose preceding endpoint
is the other possible index. -/
private theorem move (d : Triangle W a b P R m) (p : 2≤P) (base : R=m*P+1)
    (cap : q≤l/R) (plan : Supply H a b P m k l q) :
    let s := primary R m l
    let δ := b-m*a
    let r := secondary H a δ s
    Supply H a b P m k l s ∨
      (level H a δ s<H/a ∧ s-r<P-1 ∧ Supply H a b P m k l r) := by
  let s := primary R m l
  let T := need m l (l/R)
  let δ := b-m*a
  let r := secondary H a δ s
  obtain ⟨small,step⟩ := d.excess p base
  have hd : 0<δ := Nat.sub_pos_of_lt small
  have be : b=m*a+δ := (Nat.add_sub_of_le small.le).symm
  obtain ⟨_,lower,enough⟩ := limits (l:=l) d.hm base
  change P*s≤T at lower
  change l≤m*T+s at enough
  obtain ⟨u,bounds,room,left⟩ := plan
  have high : T≤∑ i, u i := (need_le d.hm).mpr ((room.trans (Nat.add_le_add_left cap _)))
  have slots : (∑ i, u i)≤P*(H/b) := by
    calc
      _ ≤ ∑ _i : Fin P, H/b := sum_le_sum fun i _ => (bounds i).2
      _ = _ := by simp
  have fit : s≤H/b := Nat.le_of_mul_le_mul_left ((lower.trans high).trans slots) d.hp
  rcases le_or_gt s q with le|lt
  · exact Or.inl ⟨u,fun i => ⟨le.trans (bounds i).1,(bounds i).2⟩,
      enough.trans (Nat.add_le_add_right (Nat.mul_le_mul_left m high) _),left⟩
  rcases le_or_gt (P-1) (s-q) with far|near
  · have cost : P-1≤m*((∑ i, u i)-T) := by
      rw [Nat.mul_sub]
      have se : s=l-m*T := rfl
      omega
    exact Or.inl (rounding d.ha d.hb d.hp small.le u (fun i => (bounds i).2)
      left enough lower high fit cost)
  have gap : (s-q)*δ<a := (Nat.mul_le_mul_right _ near.le).trans_lt step
  rcases nearby (H:=H) d.ha hd lt.le gap with same|⟨low,up,eq,drop⟩
  · exact Or.inl (redistribute d.ha d.hb be u bounds room left lt.le
      (lower.trans high) fit same)
  · have enough' : P*r≤∑ i, u i :=
      (Nat.mul_le_mul_left _ up.le).trans (lower.trans high)
    exact Or.inr ⟨drop,(Nat.sub_le_sub_left low s).trans_lt near,
      redistribute d.ha d.hb be u bounds room left low enough' (up.le.trans fit) eq⟩

/-- Complete two-candidate criterion for an arbitrary prescribed split. -/
theorem Triangle.two_candidates (d : Triangle W a b P R m) (p : 2≤P)
    (base : R=m*P+1) :
    RealSplit W H a b k l ↔
      let s := primary R m l
      let δ := b-m*a
      let r := secondary H a δ s
      Supply H a b P m k l s ∨
        (level H a δ s<H/a ∧ s-r<P-1 ∧ Supply H a b P m k l r) := by
  constructor
  · intro pack
    obtain ⟨q,cap,plan⟩ := (d.plus_one base).mp pack
    exact move d p base cap plan
  · rintro (plan|⟨_,_,plan⟩) <;> exact d.of_supply (Or.inl base) plan

/-- On this board the first choice q=1 fails and the second, q=0,
is essential for the split (10,4). -/
theorem second_needed : primary 4 1 4=1 ∧ secondary 20 4 1 1=0 ∧
    ¬Supply 20 4 5 3 1 10 4 1 ∧ RealSplit 16 20 4 5 10 4 := by
  have d : Triangle 16 4 5 3 4 1 := by
    refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_,Or.inr rfl⟩
    intro i j old
    omega
  refine ⟨by decide,by decide,?_,?_⟩
  · rintro ⟨u,h,_,ten⟩
    have low : (∑ i, spare 20 4 5 (u i))≤∑ _ : Fin 3, (3:ℕ) := by
      refine sum_le_sum fun i _ => ?_
      have := h i
      unfold spare
      omega
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at low
    omega
  · apply d.of_supply (q:=0) (Or.inr rfl)
    let u (i : Fin 3) : ℕ := if i.val=0 then 4 else 0
    refine ⟨u,?_,?_,?_⟩
    · intro i
      unfold u
      split <;> decide
    · simp [Fin.sum_univ_succ,u]
    · simp [Fin.sum_univ_succ,u,spare]

#print axioms need_le
#print axioms Triangle.two_candidates
#print axioms second_needed
end PalletLoading.Support.Sampling.Profile
