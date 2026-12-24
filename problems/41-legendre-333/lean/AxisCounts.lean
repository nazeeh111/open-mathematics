import Nine

/-! Congruences for the two nine-entry negative support counts. -/
namespace Legendre.Axis
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

abbrev N := ZMod 9

theorem pair_off_zero {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (odd : ∀ x : G, -x = x → x = 0) (f : G → ℤ) (n : ℕ)
    (h : ∀ i, i ≠ 0 → (f i + f (-i)) % (n:ℤ) = 0) :
    (∑ i, f i) % (n:ℤ) = f 0 % (n:ℤ) := by
  have zero : (∑ i ∈ univ.erase 0, (f i : ZMod n)) = 0 := by
    apply sum_involution (fun i _ => -i)
    · intro i hi
      have t := h i (mem_erase.mp hi).1
      have e : (f i + f (-i) : ℤ) ≡ 0 [ZMOD (n:ℤ)] := by
        change (f i + f (-i)) % (n:ℤ) = 0 % (n:ℤ)
        simpa using t
      simpa using (ZMod.intCast_eq_intCast_iff _ _ n).mpr e
    · intro i hi _ hh
      exact (mem_erase.mp hi).1 (odd i hh)
    · intro i _
      exact neg_neg i
    · intro i hi
      exact mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hi).1,mem_univ _⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ n).mp
  rw [Int.cast_sum, ← add_sum_erase _ _ (mem_univ (0:G)),zero,add_zero]

def except (x : N) : ℤ := if x = 0 then 0 else 1
def rem (p : N → ℤ) (x : N) := except x - p x

theorem corr_parity (p : N → ℤ) (sym : ∀ i, p (-i) % 2 = p i % 2)
    (s h : N) (hh : h+h=s) : corr p s % 2 = p h % 2 := by
  let f := fun i : N => p (i-h) * p (i+h)
  have e : corr p s = ∑ i, f i := by
    have a := Equiv.sum_comp (Equiv.subRight h) (fun i : N => p i * p (i+s))
    refine a.symm.trans (sum_congr rfl ?_)
    intro i _
    change p (i-h) * p (i-h+s) = _
    rw [← hh,← add_assoc,sub_add_cancel]
  have h2 : ∀ i, i ≠ 0 → (f i + f (-i)) % ((2:ℕ):ℤ) = 0 := by
    intro i _
    have left : -i-h = -(i+h) := by ring
    have right : -i+h = -(i-h) := by ring
    have x : p (-(i+h)) ≡ p (i+h) [ZMOD 2] := sym _
    have y : p (-(i-h)) ≡ p (i-h) [ZMOD 2] := sym _
    have z := x.mul y
    change _ % 2 = _ % 2 at z
    rw [mul_comm (p (i+h)) (p (i-h))] at z
    simp only [f,left,right,Nat.cast_ofNat]
    omega
  have a := pair_off_zero (G:=N) (by decide) f 2 h2
  have b : p (-h) ≡ p h [ZMOD 2] := sym _
  have c : p (-h) * p h ≡ p h [ZMOD 2] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
    rw [Int.cast_mul, (ZMod.intCast_eq_intCast_iff _ _ 2).mpr b]
    exact (show ∀ x : ZMod 2, x*x=x by decide) _
  rw [e]
  simpa [f] using a.trans (by simpa [f] using (show p (-h)*p h % 2 = p h % 2 from c))

private theorem four (x y u v : ℤ) (hx : x % 2 = 0)
    (hy : y % 4 = x % 4) (hu : u % 2 = v % 2) : (x*u+v*y)%4 = 0 := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, x=2*k := ⟨x/2,by omega⟩
  obtain ⟨j,hj⟩ : ∃ j : ℤ, y=x+4*j := ⟨(y-x)/4,by omega⟩
  obtain ⟨l,hl⟩ : ∃ l : ℤ, u=v+2*l := ⟨(u-v)/2,by omega⟩
  have w : x*u+v*y=4*(k*v+k*l+v*j) := by rw [hj,hk,hl];ring
  omega

theorem corr_switch (q k : N → ℤ)
    (even : ∀ i, (q i-k i)%2=0)
    (sk : ∀ i, k (-i)%2=k i%2)
    (sym : ∀ i, (q (-i)-k (-i))%4=(q i-k i)%4) (s : N) :
    corr q s % 4 = corr k s % 4 := by
  let f := fun i : N => (q i-k i)*q (i+s)
  let g := fun i : N => k i*(q (i+s)-k (i+s))
  let e := (Equiv.addRight s).trans (Equiv.neg N)
  have eq : corr q s - corr k s = ∑ i, (f i + g (e i)) := by
    rw [sum_add_distrib,Equiv.sum_comp,← sum_add_distrib]
    unfold corr
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by dsimp [f,g]; ring
  have h0 (i : N) : (f i + g (e i))%4=0 := by
    have h : -(i+s)+s = -i := by ring
    change ((q i-k i)*q (i+s) + k (-(i+s))*(q (-(i+s)+s)-k (-(i+s)+s))) % 4 = 0
    rw [h]
    exact four _ _ _ _ (even i) (sym i) (by have e₁ := even (i+s); have e₂ := sk (i+s); omega)
  have a : ((corr q s - corr k s : ℤ) : ZMod 4) = 0 := by
    rw [eq,Int.cast_sum]
    refine sum_eq_zero fun i _ => ?_
    simpa using (ZMod.intCast_eq_intCast_iff (f i + g (e i)) 0 4).mpr
      (show (f i + g (e i)) % 4 = 0 % 4 by rw [h0]; decide)
  rw [Int.cast_sub,sub_eq_zero] at a
  exact (ZMod.intCast_eq_intCast_iff _ _ 4).mp a

theorem corr_rem (p : N → ℤ) (hp : ∑ i, p i = 166) (s : N) (hs : s ≠ 0) :
    corr (rem p) s = corr p s + 7 - 332 + p s + p (-s) := by
  have aux (i : N) : rem p i * rem p (i+s) =
      p i * p (i+s) + 1 - p i - p (i+s) +
      (if i=0 then p s-1 else 0) + (if i= -s then p (-s)-1 else 0) := by
    by_cases h : i=0
    · subst i
      simp [rem,except,hs]
      ring
    by_cases e : i= -s
    · subst i
      simp [rem,except,hs]
      ring
    have z : i+s ≠ 0 := fun hh => e (eq_neg_of_add_eq_zero_left hh)
    simp [rem,except,z,h,e]
    ring
  have ht : (∑ i, p (i+s)) = 166 :=
    (Equiv.sum_comp (Equiv.addRight s) p).trans hp
  simp only [corr,aux,sum_add_distrib,sum_sub_distrib,hp,ht]
  simp [ZMod.card]
  ring

theorem half_relation (p q : N → ℤ)
    (sp : ∀ i, p (-i)%2=p i%2)
    (even : ∀ i, (q i-rem p i)%2=0)
    (sym : ∀ i, (q (-i)-rem p (-i))%4=(q i-rem p i)%4)
    (hp : ∑ i, p i = 166) (s h : N) (hs : s ≠ 0) (hh : h+h=s)
    (hc : corr p s+corr q s = 6105) : (p s+p (-s)-2*p h)%4=2 := by
  have sk (i : N) : rem p (-i)%2=rem p i%2 := by
    have e : except (-i)=except i := by simp [except]
    unfold rem
    rw [e]
    have t := sp i
    omega
  have a := corr_switch q (rem p) even sk sym s
  rw [corr_rem p hp s hs] at a
  have b := corr_parity p sp s h hh
  omega

end Legendre.Axis
