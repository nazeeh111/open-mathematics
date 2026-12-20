import Sharp.Angles

/-!
# Odd moments for the cyclic character

Products of an odd number of translates have zero sum below the
period. The proof expands one factor at a time with the addition law.
-/
namespace AJT.Weights.Path.Sector
open Finset Sharp
noncomputable section
variable {p h : ℕ} [Fact p.Prime] {z : ℝ}

def tau (z : ℝ) (x : ZMod p) : ℝ := sine z x / wave z x

lemma sine_ne (odd : p = 2*h+1) (root : C z (h+1) = C z h)
    (decr : ∀ i, i < h → C z (i+1) < C z i)
    (x : ZMod p) (ne : x ≠ 0) : sine z x ≠ 0 := by
  obtain ⟨k,hk,v⟩ := half_nat odd x
  cases k with
  | zero => exact (ne (by simpa using v)).elim
  | succ i =>
    have a := sine_pos odd root decr (⟨i,hk⟩ : Fin h)
    unfold arg at a
    rcases v with e|e
    · rw [e]; exact a.ne'
    rw [e,sine_neg]
    exact neg_ne_zero.mpr a.ne'

lemma cos_ne (odd : p = 2*h+1) (root : C z (h+1) = C z h)
    (decr : ∀ i, i < h → C z (i+1) < C z i) (x : ZMod p) :
    wave z x ≠ 0 := by
  by_cases e : x=0
  · simp [e]
  have t : (2 : ZMod p) ≠ 0 := by
    have pos : 2 ≤ p := (Fact.out : p.Prime).two_le
    have d : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      have v := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt (by omega : 2 < p),ZMod.val_zero] at v
      omega
    simpa using d
  have b := sine_ne odd root decr (2*x) (mul_ne_zero t e)
  intro van
  exact b (by rw [two_mul,sine_add odd root,van]; ring)

lemma tau_inj (odd : p = 2*h+1) (root : C z (h+1) = C z h)
    (decr : ∀ i, i < h → C z (i+1) < C z i) :
    Function.Injective (tau z (p:=p)) := by
  intro x y e
  have a := (div_eq_div_iff (cos_ne odd root decr x) (cos_ne odd root decr y)).mp e
  by_contra n
  apply sine_ne odd root decr (x-y) (sub_ne_zero.mpr n)
  rw [sub_eq_add_neg,sine_add odd root,wave_even,sine_neg,a]
  ring

private lemma mean_mul (odd : p = 2*h+1) (root : C z (h+1) = C z h) (lt : z < 2)
    (q : ZMod p) (ne : q ≠ 0) (t : ZMod p) :
    ∑ x : ZMod p, wave z (q*x+t) = 0 := by
  let F : ZMod p ≃ ZMod p :=
    { toFun := fun x => q*x+t
      invFun := fun x => (x-t)/q
      left_inv := by intro x; dsimp only; rw [add_sub_cancel_right,mul_div_cancel_left₀ _ ne]
      right_inv := by intro x; dsimp only; rw [mul_div_cancel₀ _ ne,sub_add_cancel] }
  exact (F.sum_comp (wave z)).trans (wave_mean z odd root lt.ne)

def small (p n : ℕ) (m : ℤ) := (n : ℤ) + |m| < p ∧ ((n : ℤ)+m)%2=1

lemma odd_products (odd : p = 2*h+1) (root : C z (h+1) = C z h) (lt : z < 2)
    (a b : ℕ) (m : ℤ) (t : ZMod p) (s : small p (a+b) m) :
    ∑ x : ZMod p, sine z x ^ a * wave z x ^ b * wave z ((m : ZMod p)*x+t) = 0 := by
  generalize hsum : a+b = n at s
  induction n generalizing a b m t with
  | zero =>
    have nv : (m : ZMod p) ≠ 0 := by
      intro v
      unfold small at s
      have r := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp v
      have w : |m| < (p : ℤ) := by simpa using s.1
      have zero : m = 0 := by
        by_contra nm
        have d : (p : ℤ) ∣ |m| := ((dvd_abs _ _).mpr r)
        exact (not_le.mpr w) (Int.le_of_dvd (abs_pos.mpr nm) d)
      omega
    simpa [show a=0 by omega, show b=0 by omega] using mean_mul odd root lt _ nv t
  | succ n ih =>
    have up : small p n (m+1) := by
      unfold small at s ⊢
      simp only [abs_eq_max_neg] at s ⊢
      omega
    have dn : small p n (m-1) := by
      unfold small at s ⊢
      simp only [abs_eq_max_neg] at s ⊢
      omega
    have take_one (i j : ℕ) (e : i+j=n) (u : ZMod p) :
        ∑ x : ZMod p, sine z x ^ i * wave z x ^ j * wave z (x+u) *
          wave z ((m : ZMod p)*x+t) = 0 := by
      have plus := ih i j (m+1) (t+u) e up
      have minus := ih i j (m-1) (t-u) e dn
      have eq (x : ZMod p) :
          sine z x ^ i * wave z x ^ j * wave z (x+u) * wave z ((m : ZMod p)*x+t) =
          (sine z x ^ i * wave z x ^ j * wave z (((m+1:ℤ) : ZMod p)*x+(t+u)) +
          sine z x ^ i * wave z x ^ j * wave z (((m-1:ℤ) : ZMod p)*x+(t-u))) / 2 := by
        have f := wave_add z odd root ((m : ZMod p)*x+t) (x+u)
        rw [show ((m+1:ℤ) : ZMod p)*x+(t+u)=(m : ZMod p)*x+t+(x+u) by push_cast; ring,
          show ((m-1:ℤ) : ZMod p)*x+(t-u)=(m : ZMod p)*x+t-(x+u) by push_cast; ring]
        linear_combination -(sine z x ^ i * wave z x ^ j / 2)*f
      simp_rw [eq]
      simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,plus,minus,zero_add,zero_mul]
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        simpa only [pow_zero,one_mul,pow_succ,add_zero] using take_one 0 b (by omega) 0
    | succ a =>
      have hl := take_one a b (by omega) (-1)
      have hr := take_one a b (by omega) 1
      have t0 := congrArg₂ (· - ·) hl hr
      dsimp only at t0
      rw [sub_self,← sum_sub_distrib] at t0
      rw [← t0]
      apply Fintype.sum_congr
      intro x
      rw [pow_succ,show wave z (x + -1) = wave z (x-1) by rw [sub_eq_add_neg]]
      unfold sine
      ring

lemma initial (odd : p = 2*h+1) (root : C z (h+1) = C z h)
    (decr : ∀ i, i < h → C z (i+1) < C z i) (lt : z < 2)
    (k : ℕ) (hk : k ≤ p-3) (b : ZMod p) (nb : b ≠ 0) (t : ZMod p) :
    ∑ a : ZMod p, tau z (a*b)^k * wave z (a*b+t) * wave z (a*b)^(p-3) = 0 := by
  have pos := (Fact.out : p.Prime).two_le
  have v := odd_products odd root lt k (p-3-k) 1 t (by
    unfold small
    rw [abs_one]
    omega)
  simp only [Int.cast_one,one_mul] at v
  let e : ZMod p ≃ ZMod p :=
    { toFun := fun a => a*b
      invFun := fun a => a/b
      left_inv := by intro a; dsimp only; rw [mul_div_cancel_right₀ _ nb]
      right_inv := by intro a; dsimp only; rw [div_mul_cancel₀ _ nb] }
  rw [← v]
  conv_rhs => rw [← e.sum_comp]
  apply Fintype.sum_congr
  intro a
  change _ = sine z (a*b)^k * wave z (a*b)^(p-3-k) * wave z (a*b+t)
  rw [tau,div_pow,mul_right_comm,
    show wave z (a*b)^(p-3) = wave z (a*b)^k * wave z (a*b)^(p-3-k) from
      by rw [← pow_add,Nat.add_sub_of_le hk],
    ← mul_assoc _ (wave z (a*b)^k),div_mul_cancel₀ _ (pow_ne_zero k (cos_ne odd root decr _))]

lemma nonunit (odd : p=2*h+1) (root : C z (h+1) = C z h)
    (decr : ∀ i, i < h → C z (i+1) < C z i) (big : 5≤p) :
    wave z (1 : ZMod p)^2 ≠ 1 := by
  have l : wave z ((2 : ℕ) : ZMod p) < wave z ((1 : ℕ) : ZMod p) := by
    rw [wave_small z odd 2 (by omega),wave_small z odd 1 (by omega)]
    exact div_lt_div_of_pos_right (decr 1 (by omega)) (by norm_num)
  have r : wave z ((1 : ℕ) : ZMod p) < 1 := by
    rw [wave_small z odd 1 (by omega)]
    have a := decr 0 (by omega)
    rw [C_zero] at a
    linarith
  have f := wave_add z odd root (1 : ZMod p) 1
  rw [sub_self,wave_zero] at f
  intro u
  rw [one_add_one_eq_two, mul_assoc, ← pow_two,u] at f
  norm_num at l r
  linarith

#print axioms initial
#print axioms nonunit
#print axioms odd_products
end
end AJT.Weights.Path.Sector
