import ProfileMinusCost

/-! Lowering an upper bound by less than one floor interval.
If the clipped counts fall below the required total, at least one
strip was already below the new cap. Thus at most P−1 strips can
lose a floor unit. -/

namespace PalletLoading.Support.Sampling.Profile
open Finset

variable {H a b P m k l q s δ T : ℕ}

private theorem value (ha : 0<a) (hb : 0<b) (eq : m*a=b+δ) (t : ℕ)
    (fit : t≤H/b) : spare H a b t + m*t=gained H a δ t := by
  have g := (Nat.le_div_iff_mul_le hb).mp fit
  have e : a*(m*t)=t*b+t*δ := by rw [← mul_assoc,mul_comm a m,eq]; ring
  unfold spare gained
  rw [show H+t*δ=H-t*b+a*(m*t) by omega,Nat.add_mul_div_left _ _ ha]

private theorem values (ha : 0<a) (hb : 0<b) (eq : m*a=b+δ)
    (u : Fin P → ℕ) (fit : ∀ i, u i≤H/b) :
    (∑ i, spare H a b (u i))+m*(∑ i, u i)=∑ i, gained H a δ (u i) := by
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => value ha hb eq _ (fit i)

private theorem step (ha : 0<a) (gap : (q-s)*δ<a) :
    gained H a δ q≤gained H a δ s+1 := by
  have high : H+s*δ < (gained H a δ s+1)*a :=
    (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
  rw [Nat.sub_mul] at gap
  apply Nat.le_of_lt_succ
  rw [gained,Nat.div_lt_iff_lt_mul ha,Nat.succ_mul]
  omega

theorem clip (ha : 0<a) (hb : 0<b) (eq : m*a=b+δ) (le : s≤q)
    (gap : (q-s)*δ<a) (bound : q≤H/b)
    (u : Fin P → ℕ) (cap : ∀ i, u i≤q) (left : k≤∑ i, spare H a b (u i))
    (enough : l+s≤m*T) (fit : T≤P*s) (high : T≤∑ i, u i)
    (save : P-1≤m*((∑ i, u i)-T)) : Capped H a b P m k l s := by
  let w (i) := min s (u i)
  rcases le_or_gt T (∑ i, w i) with full|short
  · refine ⟨le.trans bound,w,fun i => min_le_left _ _,
      enough.trans (Nat.mul_le_mul_left m full),left.trans ?_⟩
    apply sum_le_sum
    intro i _
    exact Nat.div_le_div_right (Nat.sub_le_sub_left
      (Nat.mul_le_mul_right b (min_le_right s (u i))) H)
  have slack : (∑ i, (s-w i))+(∑ i, w i)=P*s := by
    rw [← sum_add_distrib,sum_congr rfl
      (fun i _ => Nat.sub_add_cancel (show w i≤s from min_le_left _ _))]
    simp
  obtain ⟨d,limits,total⟩ := allocate (q:=0) (N:=T-∑ i, w i)
    (fun i => s-w i) (fun _ => Nat.zero_le _) (by simp) (by dsimp only; omega)
  let v (i) := w i+d i
  have bounds (i) : w i≤v i ∧ v i≤s := by
    have := (limits i).2
    have hi : w i≤s := min_le_left _ _
    unfold v
    omega
  have exactT : (∑ i, v i)=T := by
    unfold v
    rw [sum_add_distrib,total,Nat.add_sub_of_le short.le]
  have gain (i) : gained H a δ (u i)≤gained H a δ (v i)+1 := by
    apply le_trans _ (Nat.add_le_add_right (gained_mono H a δ (bounds i).1) 1)
    unfold w
    rcases le_total s (u i) with h|h
    · rw [min_eq_left h]
      exact (gained_mono H a δ (cap i)).trans (step ha gap)
    · rw [min_eq_right h]
      omega
  have exists_below : ∃ i, u i<s := by
    apply Classical.byContradiction
    intro bad
    have e (i) : w i=s := min_eq_left (le_of_not_gt fun lt => bad ⟨i,lt⟩)
    have totalW : (∑ i, w i)=P*s := by simp [e]
    omega
  obtain ⟨j,below⟩ := exists_below
  have strict : gained H a δ (u j)<gained H a δ (v j)+1 := by
    have h := gained_mono H a δ (bounds j).1
    unfold w at h
    rw [min_eq_right below.le] at h
    omega
  have g : (∑ i, gained H a δ (u i))<∑ i, (gained H a δ (v i)+1) :=
    sum_lt_sum (fun i _ => gain i) ⟨j,mem_univ _,strict⟩
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
    ← values ha hb eq u (fun i => (cap i).trans bound),
    ← values ha hb eq v (fun i => (bounds i).2.trans (le.trans bound)),exactT] at g
  rw [Nat.mul_sub] at save
  have := Nat.mul_le_mul_left m high
  refine ⟨le.trans bound,v,fun i => (bounds i).2,?_,by omega⟩
  rwa [exactT]

#print axioms clip
end PalletLoading.Support.Sampling.Profile
