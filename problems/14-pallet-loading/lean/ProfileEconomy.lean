import ProfileSlots

/-! Horizontal room after reserving vertical bands on P strips.
If the number of removed layers changes within one floor interval, the
band counts can be adjusted without reducing total horizontal room.
A larger change can pay for all P independent roundings at once. -/

namespace PalletLoading.Support.Sampling.Profile
open Finset

variable {W H a b P R m k l q s T δ : ℕ}

/-- The forbidden profile with one long side and m(P−1)+1 short
sides forces a small positive excess in b over ma. -/
theorem Triangle.excess (d : Triangle W a b P R m)
    (p : 2≤P) (r : R=m*P+1) : m*a<b ∧ (P-1)*(b-m*a)<a := by
  have e : P-1+1=P := Nat.sub_add_cancel (show 1≤P by omega)
  have bad : W<b+(m*(P-1)+1)*a := by
    apply lt_of_not_ge
    intro h
    have f := d.fits 1 (m*(P-1)+1) (by simpa using h)
    have g := congrArg (fun z => m*z*P) e
    rw [r] at f
    linarith only [f,g,p]
  have pure := d.y
  rw [r] at pure
  have less : m*a<b := by
    have g := congrArg (fun z => m*z*a) e
    linarith only [pure,bad,g]
  refine ⟨less,?_⟩
  rw [Nat.mul_sub]
  have g := congrArg (fun z => z*b) e
  have h : (P-1)*b < (P-1)*(m*a)+a := by linarith only [d.x,bad,g]
  have := d.ha
  omega

/-- After crediting m horizontal slots for each band, the remaining
room depends only on the small excess δ. -/
def level (H a δ u : ℕ) := (H-u*δ)/a

theorem level_mono (H a δ : ℕ) (le : q≤s) : level H a δ s ≤ level H a δ q := by
  apply Nat.div_le_div_right
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ le) _

private theorem credit (ha : 0<a) (hb : 0<b) (eq : b=m*a+δ) (u : ℕ)
    (fit : u≤H/b) : spare H a b u + m*u=level H a δ u := by
  have g := (Nat.le_div_iff_mul_le hb).mp fit
  have e : u*b=u*δ+a*(m*u) := by rw [eq]; ring
  unfold spare level
  rw [show H-u*δ=H-u*b+a*(m*u) by omega,Nat.add_mul_div_left _ _ ha]

private theorem credits (ha : 0<a) (hb : 0<b) (eq : b=m*a+δ)
    (u : Fin P → ℕ) (fit : ∀ i, u i≤H/b) :
    (∑ i, spare H a b (u i))+m*(∑ i, u i)=∑ i, level H a δ (u i) := by
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => credit ha hb eq _ (fit i)

private theorem total_le {M : ℕ} {u : Fin P → ℕ} (h : ∀ i, u i≤M) :
    (∑ i, u i)≤P*M := by
  calc
    _ ≤ ∑ _ : Fin P, M := sum_le_sum fun i _ => h i
    _ = _ := by simp

private theorem floor_band (ha : 0<a) (hb : 0<b) (hp : 0<P)
    (u : Fin P → ℕ) (fit : ∀ i, u i≤H/b) :
    (∑ i, u i)*b+(∑ i, spare H a b (u i))*a ≤ P*H ∧
    P*H < (∑ i, u i)*b+(∑ i, spare H a b (u i))*a+P*a := by
  have bounds (i : Fin P) :
      u i*b+spare H a b (u i)*a≤H ∧ H<u i*b+spare H a b (u i)*a+a := by
    have old := (Nat.le_div_iff_mul_le hb).mp (fit i)
    have lo := Nat.div_mul_le_self (H-u i*b) a
    have hi := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self ((H-u i*b)/a))
    rw [Nat.succ_mul] at hi
    unfold spare
    omega
  have low : (∑ i, (u i*b+spare H a b (u i)*a))≤∑ _ : Fin P, H :=
    sum_le_sum fun i _ => (bounds i).1
  have high : (∑ _ : Fin P, H)<∑ i, (u i*b+spare H a b (u i)*a+a) :=
    sum_lt_sum (fun i _ => (bounds i).2.le) ⟨⟨0,hp⟩,mem_univ _,(bounds _).2⟩
  simp only [sum_add_distrib,← sum_mul,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at low high
  exact ⟨low,high⟩

/-- Raise every strip count below s, then redistribute from the
larger counts. The total number of bands is unchanged. -/
theorem redistribute (ha : 0<a) (hb : 0<b) (eq : b=m*a+δ)
    (u : Fin P → ℕ) (bounds : ∀ i, q≤u i ∧ u i≤H/b)
    (enough : l≤m*(∑ i, u i)+q) (room : k≤∑ i, spare H a b (u i))
    (rise : q≤s) (space : P*s≤∑ i, u i) (fits : s≤H/b)
    (same : level H a δ s=level H a δ q) : Supply H a b P m k l s := by
  let w (i) := max (u i) s
  have large : (∑ i, u i)≤∑ i, w i := sum_le_sum fun i _ => le_max_left _ _
  obtain ⟨v,valid,total⟩ := allocate w (fun i => le_max_right _ _) space large
  have fit (i) : v i≤H/b :=
    (valid i).2.trans (max_le (bounds i).2 fits)
  have gains (i) : level H a δ (u i) ≤ level H a δ (v i) := by
    apply le_trans _ (level_mono H a δ (valid i).2)
    unfold w
    rcases le_total (u i) s with e|e
    · rw [max_eq_right e,same]
      exact level_mono H a δ (bounds i).1
    · rw [max_eq_left e]
  have h := sum_le_sum (s:=univ) (fun i _ => gains i)
  rw [← credits ha hb eq u (fun i => (bounds i).2),← credits ha hb eq v fit,total] at h
  exact ⟨v,fun i => ⟨(valid i).1,fit i⟩,by rw [total]; omega,by omega⟩

/-- Saving m times the change in band counts pays for a loss of
less than P horizontal slots in rounding P independent floors. -/
theorem rounding (ha : 0<a) (hb : 0<b) (hp : 0<P) (base : m*a≤b)
    (u : Fin P → ℕ) (fit : ∀ i, u i≤H/b)
    (room : k≤∑ i, spare H a b (u i))
    (enough : l≤m*T+s) (low : P*s≤T) (high : T≤∑ i, u i)
    (space : s≤H/b) (save : P-1≤m*((∑ i, u i)-T)) : Supply H a b P m k l s := by
  obtain ⟨v,valid,total⟩ := allocate (fun _ : Fin P => H/b) (fun _ => space) low
    (by simpa using high.trans (total_le fit))
  have target : T*b+(P-1)*a≤(∑ i, u i)*b := by
    calc
      _ ≤ T*b+m*((∑ i, u i)-T)*a := Nat.add_le_add_left (Nat.mul_le_mul_right a save) _
      _ = T*b+((∑ i, u i)-T)*(m*a) := by ring
      _ ≤ T*b+((∑ i, u i)-T)*b := Nat.add_le_add_left (Nat.mul_le_mul_left _ base) _
      _ = _ := by rw [← add_mul,Nat.add_sub_of_le high]
  have old := (floor_band ha hb hp u fit).1
  have new := (floor_band ha hb hp v (fun i => (valid i).2)).2
  rw [total] at new
  have exactP : (P-1)*a+a=P*a := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hp]
  refine ⟨v,valid,by rw [total]; exact enough,?_⟩
  apply le_of_not_gt
  intro bad
  have h := Nat.mul_le_mul_right a bad
  rw [Nat.succ_mul] at h
  have c := Nat.mul_le_mul_right a room
  omega

#print axioms Triangle.excess
#print axioms redistribute
#print axioms rounding
end PalletLoading.Support.Sampling.Profile
