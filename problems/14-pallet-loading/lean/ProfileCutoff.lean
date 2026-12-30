import ProfileClip
import ProfileDecision

/-! A common cutoff for both signs. If shifting by d changes the
rounded total by enough to pay for P−1 floor losses, a successful
second candidate implies success of the first. -/

namespace PalletLoading.Support.Sampling.Profile
open Finset Progression

variable {W H a b P R m k l q s d δ : ℕ}

def gain (m d : ℕ) := m*need m d 0
def Eligible (P m d : ℕ) := 0<d ∧ gain m d≤P-2

theorem gain_lower (hm : 0<m) : d≤gain m d := by
  have cost := (need_le (l:=d) (Q:=0) hm).mp le_rfl
  simpa [gain] using cost

theorem Eligible.bounds (e : Eligible P m d) (hm : 0<m) : d≤P-2 ∧ m≤P-2 := by
  have h : 0<need m d 0 := by
    have value := gain_lower (d:=d) hm
    unfold gain at value
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,mul_zero] at value
    exact (not_le.mpr e.1) value
  exact ⟨(gain_lower hm).trans e.2,(Nat.le_mul_of_pos_right _ h).trans e.2⟩

private theorem earlier (ha : 0<a) (hd : 0<δ) (low : level H a δ s<H/a) :
    secondary H a δ s<s := by
  have e : H-s*δ<(level H a δ s+1)*a :=
    (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
  have f : (level H a δ s+1)*a≤H := (Nat.le_div_iff_mul_le ha).mp low
  unfold secondary
  rw [Nat.div_lt_iff_lt_mul hd]
  omega

private theorem later (ha : 0<a) (hd : 0<δ) : s<nextCap H a δ s := by
  have e : H+s*δ<(gained H a δ s+1)*a :=
    (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
  apply lt_of_not_ge
  intro bad
  have f := (need_le hd).mp bad
  rw [mul_comm δ s] at f
  omega

private theorem plus (w : Triangle W a b P R m) (p : 2≤P) (base : R=m*P+1)
    (choice : s=primary R m l) (earlier : q<s) (saving : P-1≤gain m (s-q))
    (plan : Supply H a b P m k l q) : Supply H a b P m k l s := by
  let Q := l/R
  let T := need m l Q
  have amount : l≤m*T+Q := (need_le w.hm).mp le_rfl
  have se : s=l-m*T := choice
  have small : s≤Q := by omega
  have lower : P*s≤T := by
    have cost : Q*R≤l := Nat.div_mul_le_self l R
    rw [show Q*R=m*(P*Q)+Q by rw [base]; ring] at cost
    exact (Nat.mul_le_mul_left P small).trans
      (Nat.le_of_mul_le_mul_left (by omega : m*(P*Q)≤m*T) w.hm)
  obtain ⟨u,bounds,room,left⟩ := plan
  have high : T≤∑ i, u i := (need_le w.hm).mpr (by omega)
  have slots : (∑ i, u i)≤P*(H/b) := by
    calc
      _ ≤ ∑ _i : Fin P, H/b := sum_le_sum fun i _ => (bounds i).2
      _ = _ := by simp
  have fit : s≤H/b := Nat.le_of_mul_le_mul_left ((lower.trans high).trans slots) w.hp
  have change : need m (s-q) 0≤(∑ i, u i)-T := by
    rw [need_le w.hm,Nat.mul_sub]
    omega
  exact rounding w.ha w.hb w.hp (w.excess p base).1.le u (fun i => (bounds i).2)
    left (by omega : l≤m*T+s) lower high fit (saving.trans (Nat.mul_le_mul_left _ change))

private theorem minus (w : OneLess W a b P R m) (choice : s=firstCap H b R m l)
    (later : s<q) (near : q-s<P) (saving : P-1≤gain m (q-s))
    (plan : Capped H a b P m k l q) : Capped H a b P m k l s := by
  let C := minimumCap R l
  let T := minimumTotal R m l
  obtain ⟨bound,u,cap,room,left⟩ := plan
  have se : s=m*T-l := by
    have e : s=min (H/b) (m*T-l) := choice
    omega
  have base : l+C≤m*T := by simpa using (need_le w.hm).mp (le_refl T)
  have low : C≤s := by omega
  have target : T≤P*s := by
    have old := (need_le w.hr).mp low
    rw [add_zero] at old
    apply (need_le w.hm).mpr
    rw [add_zero,← mul_assoc,← w.rem,add_mul,one_mul]
    omega
  have high : T≤∑ i, u i := (need_le w.hm).mpr (by omega)
  have delta : m*a=b+(m*a-b) := (Nat.add_sub_of_le w.excess.1.le).symm
  have gap : (q-s)*(m*a-b)<a :=
    (Nat.mul_le_mul_right _ (by omega : q-s≤P-1)).trans_lt w.excess.2
  have change : need m (q-s) 0≤(∑ i, u i)-T := by
    rw [need_le w.hm,Nat.mul_sub]
    omega
  exact clip w.ha w.hb delta later.le gap bound u cap left (by omega : l+s≤m*T)
    target high (saving.trans (Nat.mul_le_mul_left _ change))

theorem Triangle.plus_sharp (w : Triangle W a b P R m) (p : 2≤P)
    (base : R=m*P+1) :
    RealSplit W H a b k l ↔
      let s := primary R m l
      let δ := b-m*a
      let r := secondary H a δ s
      LowerHull H a b P m k l s ∨
        (level H a δ s<H/a ∧ Eligible P m (s-r) ∧ LowerHull H a b P m k l r) := by
  rw [w.plus_test p base]
  dsimp only [PlusTest]
  let s := primary R m l
  let r := secondary H a (b-m*a) s
  constructor
  · rintro (h|⟨level,_,h⟩)
    · exact Or.inl h
    have lt : r<s := earlier w.ha (Nat.sub_pos_of_lt (w.excess p base).1) level
    rcases le_or_gt (gain m (s-r)) (P-2) with low|high
    · exact Or.inr ⟨level,⟨Nat.sub_pos_of_lt lt,low⟩,h⟩
    have old := (supply_hull w.ha w.hb w.hp w.hm).mpr h
    exact Or.inl ((supply_hull w.ha w.hb w.hp w.hm).mp
      (plus w p base rfl lt (show P-1≤gain m (s-r) by omega) old))
  · rintro (h|⟨level,e,h⟩)
    · exact Or.inl h
    have := (e.bounds w.hm).1
    exact Or.inr ⟨level,by omega,h⟩

theorem OneLess.minus_sharp (w : OneLess W a b P R m) (p : 2≤P) (mult : 2≤m) :
    RealSplit W H a b k l ↔
      let s := firstCap H b R m l
      let δ := m*a-b
      let r := nextCap H a δ s
      UpperHull H a b P m k l s ∨
        (Eligible P m (r-s) ∧ UpperHull H a b P m k l r) := by
  rw [w.minus_test p mult]
  dsimp only [MinusTest]
  let s := firstCap H b R m l
  let r := nextCap H a (m*a-b) s
  constructor
  · rintro (h|⟨_,near,h⟩)
    · exact Or.inl h
    have lt : s<r := later w.ha (Nat.sub_pos_of_lt w.excess.1)
    rcases le_or_gt (gain m (r-s)) (P-2) with low|high
    · exact Or.inr ⟨⟨Nat.sub_pos_of_lt lt,low⟩,h⟩
    have old := (capped_hull w.ha w.hb w.hp w.hm).mpr h
    exact Or.inl ((capped_hull w.ha w.hb w.hp w.hm).mp
      (minus w rfl lt near (show P-1≤gain m (r-s) by omega) old))
  · rintro (h|⟨e,h⟩)
    · exact Or.inl h
    have := (e.bounds w.hm).1
    exact Or.inr ⟨h.1,by omega,h⟩

#print axioms gain_lower
#print axioms Eligible.bounds
#print axioms Triangle.plus_sharp
#print axioms OneLess.minus_sharp
end PalletLoading.Support.Sampling.Profile
