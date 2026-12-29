import ProfileMinusBuild
import ProfileSlots

/-! For the one-shorter width, use the positive cap q on each vertical
count instead of the signed index −q. The vertical total must reach
the ceiling of (l+q)/m. -/

namespace PalletLoading.Support.Sampling.Profile
open Finset Progression

variable {W H a b P R m k l q s δ N : ℕ}

def Capped (H a b P m k l q : ℕ) : Prop :=
  q≤H/b ∧ ∃ u : Fin P → ℕ, (∀ i, u i≤q) ∧
    l+q≤m*(∑ i, u i) ∧ k≤∑ i, spare H a b (u i)

private theorem sum_cap {u : Fin P → ℕ} (h : ∀ i, u i≤q) : (∑ i, u i)≤P*q := by
  calc
    _ ≤ ∑ _ : Fin P, q := sum_le_sum fun i _ => h i
    _ = _ := by simp

theorem OneLess.capped (d : OneLess W a b P R m) :
    RealSplit W H a b k l ↔ ∃ q, l≤R*q ∧ Capped H a b P m k l q := by
  rw [d.exact]
  constructor
  · rintro ⟨u,v,fit,total,h⟩
    obtain ⟨j,_,top⟩ := exists_max_image (univ : Finset (Fin P)) u
      ⟨⟨0,d.hp⟩,mem_univ _⟩
    have upper (i) := top i (mem_univ _)
    have enough := (h j).trans (Nat.mul_le_mul_left m (sum_cap upper))
    rw [← mul_assoc,← d.rem,add_mul,one_mul] at enough
    refine ⟨u j,by omega,(Nat.le_div_iff_mul_le d.hb).mpr
      ((Nat.le_add_right _ _).trans (fit j)),u,upper,h j,?_⟩
    rw [← total]
    refine sum_le_sum fun i _ => ?_
    unfold spare
    rw [Nat.le_div_iff_mul_le d.ha]
    have := fit i
    omega
  · rintro ⟨q,_,bound,u,cap,room,lo⟩
    obtain ⟨v,h,total⟩ := allocate (q:=0) (fun i => spare H a b (u i))
      (fun _ => Nat.zero_le _) (by simp) lo
    refine ⟨u,v,?_,total,fun i => (Nat.add_le_add_left (cap i) l).trans room⟩
    intro i
    have high := (Nat.le_div_iff_mul_le d.hb).mp ((cap i).trans bound)
    have c := (Nat.le_div_iff_mul_le d.ha).mp (h i).2
    omega

def gained (H a δ u : ℕ) := (H+u*δ)/a

theorem gained_mono (H a δ : ℕ) (le : q≤s) : gained H a δ q≤gained H a δ s :=
  Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)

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

/-- Lower the cap within one floor interval. If the old total no
longer fits, fill every strip up to the smaller cap. Otherwise preserve
the total by moving bands to the other strips. -/
theorem Capped.tighten (f : Capped H a b P m k l q) (ha : 0<a) (hb : 0<b)
    (eq : m*a=b+δ) (le : s≤q) (same : gained H a δ s=gained H a δ q)
    (room : l+s≤m*(P*s)) : Capped H a b P m k l s := by
  obtain ⟨bound,u,cap,enough,h⟩ := f
  let w (i) := min s (u i)
  let T := min (∑ i, u i) (P*s)
  have small : (∑ i, w i)≤T :=
    le_min (sum_le_sum fun i _ => min_le_right _ _) (sum_cap (fun i => min_le_left _ _))
  have fit : T≤P*s := min_le_right _ _
  have old : T≤∑ i, u i := min_le_left _ _
  have balance : (∑ i, (s-w i))+(∑ i, w i)=P*s := by
    rw [← sum_add_distrib,sum_congr rfl
      (fun i _ => Nat.sub_add_cancel (show w i≤s from min_le_left _ _))]
    simp
  obtain ⟨d,limits,total⟩ := allocate (q:=0) (N:=P*s-T)
    (fun i => s-w i) (fun _ => Nat.zero_le _) (by simp) (by dsimp only; omega)
  let v (i) := s-d i
  have interval (i) : w i≤v i ∧ v i≤s := by
    have := (limits i).2
    have hi : w i≤s := min_le_left _ _
    unfold v
    omega
  have add : (∑ i, v i)+(∑ i, d i)=P*s := by
    rw [← sum_add_distrib]
    have e (i) : v i+d i=s :=
      Nat.sub_add_cancel ((limits i).2.trans (Nat.sub_le _ _))
    rw [sum_congr rfl (fun i _ => e i)]
    simp
  have exactT : (∑ i, v i)=T := by omega
  have gain (i) : gained H a δ (u i) ≤ gained H a δ (v i) := by
    apply le_trans _ (gained_mono H a δ (interval i).1)
    unfold w
    rcases le_total s (u i) with a|a
    · rw [min_eq_left a,same]
      exact gained_mono H _ δ (cap i)
    · rw [min_eq_right a]
  have g := sum_le_sum (s:=univ) (fun i _ => gain i)
  rw [← values ha hb eq u (fun i => (cap i).trans bound),
    ← values ha hb eq v (fun i => (interval i).2.trans (le.trans bound)),exactT] at g
  have cost := Nat.mul_le_mul_left m old
  refine ⟨le.trans bound,v,fun i => (interval i).2,?_,by omega⟩
  rw [exactT]
  unfold T
  rcases le_total (∑ i, u i) (P*s) with e|e
  · rw [min_eq_left e]
    omega
  · rw [min_eq_right e]
    exact room

/-- A saving of at least P units of m times the total pays for the
rounding loss. The width assumption ensures Pδ ≤ ma. -/
theorem OneLess.saving (d : OneLess W a b P R m) (p : 2≤P) (mult : 2≤m)
    (save : P≤m*N) : (P-1)*a ≤ N*b := by
  let δ := m*a-b
  have low := d.excess.1
  have bound : (P-1)*δ<a := d.excess.2
  have e : P*δ=(P-1)*δ+δ := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel d.hp]
  have single := Nat.le_mul_of_pos_left δ (show 0<P-1 by omega)
  have hi := Nat.mul_le_mul_right a mult
  rw [two_mul] at hi
  have delta : P*δ≤m*a := by omega
  have sum := congrArg (fun t => P*t) (show m*a=b+δ from (Nat.add_sub_of_le low.le).symm)
  have total := congrArg (fun t => t*m*a) (Nat.sub_add_cancel d.hp)
  apply Nat.le_of_mul_le_mul_left _ d.hm
  linarith only [delta,sum,total,Nat.mul_le_mul_right b save]

#print axioms OneLess.capped
#print axioms Capped.tighten
#print axioms OneLess.saving
end PalletLoading.Support.Sampling.Profile
