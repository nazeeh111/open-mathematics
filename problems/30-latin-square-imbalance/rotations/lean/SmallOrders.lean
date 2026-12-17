import Isolate

/-! Sharpness at the two remaining orders forces incompatible cross ranks. -/

namespace Balance.Rotation
open Function
variable {n : ℕ} [NeZero n]

lemma seven (P : Layout n) (hn : n=7)
    (hp : P.window) (h : Stable P) (g : Stable (rotate P 1 (by omega))) (i : Fin n) :
    let T := advance P (d:=1) (by omega)
    profile P T i 3 = 5 ∧ profile P T i 6 = 6 := by
  intro T
  let u := profile P T i
  have ht : Long T := advance_long P (by omega) h g
  have a (l k : ℕ) (hl : l ≤ 4) (he : l/2 ≤ k) (hk : k < 7) :
      l ≤ u k ∨ l ≤ u (k+1) :=
    isolated_low P (Or.inl hn) hp h g i l k (by omega) he (by omega)
  have b : u 5 < 5 ∨ u 6 < 5 :=
    isolated_high P (Or.inl hn) hp h g i 5 5 (by omega) (by omega) (by omega)
  have c (j : ℕ) (hj : j < 7) :
      2*(j:ℤ)-n ≤ u j ∧ u j ≤ if j=0 then 0 else 2*(j:ℤ)-1 :=
    cone P (by omega) h g i j (by omega)
  have d (j k : ℕ) (hj : j < 7) (hk : k < 7) (he : j ≠ k) : u j ≠ u k :=
    diff_profile P T ht i (by omega) (by omega) he
  have c1 := c 1 (by decide)
  have c2 := c 2 (by decide)
  have c3 := c 3 (by decide)
  have c5 := c 5 (by decide)
  have c6 := c 6 (by decide)
  norm_num at c1 c2 c3 c5 c6
  have a3 := a 3 1 (by decide) (by decide) (by decide)
  have a4 := a 4 2 (by decide) (by decide) (by decide)
  have d25 := d 2 5 (by decide) (by decide) (by decide)
  have d35 := d 3 5 (by decide) (by decide) (by decide)
  have d36 := d 3 6 (by decide) (by decide) (by decide)
  have z : u 6 < n := (index_entry P (T^[6] i) i).2
  change u 3 = 5 ∧ u 6 = 6
  norm_num at a3 a4
  omega

lemma ten (P : Layout n) (hn : n=10)
    (hp : P.window) (h : Stable P) (g : Stable (rotate P 1 (by omega))) (i : Fin n) :
    let T := advance P (d:=1) (by omega)
    profile P T i 4 = 7 ∧ 8 ≤ profile P T i 6 := by
  intro T
  let u := profile P T i
  have ht : Long T := advance_long P (by omega) h g
  have a (l k : ℕ) (hl : l ≤ 6) (he : l/2 ≤ k) (hk : k < 10) :
      l ≤ u k ∨ l ≤ u (k+1) :=
    isolated_low P (Or.inr hn) hp h g i l k (by omega) he (by omega)
  have b (k : ℕ) : u k < 7 ∨ u (k+1) < 7 :=
    isolated_high P (Or.inr hn) hp h g i 7 k (by omega) (by omega) (by omega)
  have c (j : ℕ) (hj : j < 10) :
      2*(j:ℤ)-n ≤ u j ∧ u j ≤ if j=0 then 0 else 2*(j:ℤ)-1 :=
    cone P (by omega) h g i j (by omega)
  have d (j k : ℕ) (hj : j < 10) (hk : k < 10) (he : j ≠ k) : u j ≠ u k :=
    diff_profile P T ht i (by omega) (by omega) he
  have c3 := c 3 (by decide)
  have c4 := c 4 (by decide)
  have c8 := c 8 (by decide)
  have c9 := c 9 (by decide)
  have a3 := a 6 3 (by decide) (by decide) (by decide)
  have a5 := a 6 5 (by decide) (by decide) (by decide)
  have b8 := b 8
  have b4 := b 4
  norm_num at c3 c4 c8 c9 a3 a5 b8 b4
  have d48 := d 4 8 (by decide) (by decide) (by decide)
  have d58 := d 5 8 (by decide) (by decide) (by decide)
  have d68 := d 6 8 (by decide) (by decide) (by decide)
  have d46 := d 4 6 (by decide) (by decide) (by decide)
  change u 4 = 7 ∧ 8 ≤ u 6
  omega

theorem seven_impossible (P : Layout n) (hn : n=7)
    (hp : P.window) (h : Stable P) (g : Stable (rotate P 1 (by omega))) : False := by
  let T := advance P (d:=1) (by omega)
  let i : Fin n := 0
  have ht : Long T := advance_long P (by omega) h g
  obtain ⟨b,hb⟩ := cross P (d:=1) (by omega) g (T^[2] i) i
  have f : entry P (T (T^[2] i)) i = 5 := by
    rw [←iterate_succ_apply' T 2]; exact (seven P hn hp h g i).1
  have z : T^[6] (T^[2] i) = T i := by
    rw [←iterate_add_apply,show 6+2=n+1 by omega,iterate_succ_apply',lap T ht i]
  have e : entry P (T i) (T^[2] i) = 6 := by
    have eh : entry P (T^[6] (T^[2] i)) (T^[2] i) = 6 := (seven P hn hp h g (T^[2] i)).2
    rwa [z] at eh
  change |entry P (T (T^[2] i)) i + entry P (T i) (T^[2] i) -
    2*↑(1:ℕ) - b*n| ≤ 1 at hb
  rw [f,e,abs_eq_max_neg,show (n:ℤ)=7 by omega] at hb
  omega

theorem ten_impossible (P : Layout n) (hn : n=10)
    (hp : P.window) (h : Stable P) (g : Stable (rotate P 1 (by omega))) : False := by
  let T := advance P (d:=1) (by omega)
  let i : Fin n := 0
  have ht : Long T := advance_long P (by omega) h g
  have neq : T^[4] i ≠ i := ht 3 i (by omega)
  have f : entry P (T^[4] i) i = 7 := (ten P hn hp h g i).1
  have z : T^[6] (T^[4] i) = i := by
    rw [←iterate_add_apply,show 6+4=n by omega,lap T ht i]
  have e : 8 ≤ entry P i (T^[4] i) := by
    have he : 8 ≤ entry P (T^[6] (T^[4] i)) (T^[4] i) :=
      (ten P hn hp h g (T^[4] i)).2
    rwa [z] at he
  have he := h (T^[4] i) i
  rw [one_change P _ _ _ neq,abs_eq_max_neg] at he
  unfold entry at f e
  omega

theorem no_three (P : Layout n) (hn : n % 3 = 1) (hl : 7 ≤ n) :
    let Q := rotate P 1 (by omega)
    let R := rotate Q 1 (by omega)
    let b : ℚ := 4*(n:ℚ)*(n-1)/9
    ¬ (P.imbalance = b ∧ Q.imbalance = b ∧ R.imbalance = b) := by
  intro Q R b
  rintro ⟨hp,hq,hr⟩
  have a := (P.equality hn).mp hp
  have c := (Q.equality hn).mp hq
  have d := (R.equality hn).mp hr
  have h := stable_pair P a _ c
  have g := stable_pair Q c _ d
  rcases (show n = 7 ∨ n = 10 ∨ 11 ≤ n by omega) with h7|h10|hL
  · exact seven_impossible P h7 a h g
  · exact ten_impossible P h10 a h g
  · exact incompatible P hn hL a h g

end Balance.Rotation
