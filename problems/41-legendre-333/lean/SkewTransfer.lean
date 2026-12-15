import Modular

/-! A skew projected word inherits the order-three symmetry of its
correlation. Integer proof by polarization and doubling, with both
projections allowed to have entries in {-3,-1,1,3}. -/
namespace Legendre.SkewTransfer
open Finset
abbrev N := ZMod 111
abbrev W := N → ℤ

def square (x : W) (s : N) : ℤ := ∑ i, x i * x (s-i)

theorem two_unit : IsUnit (2:N) :=
  ⟨⟨2,56,by decide,by decide⟩,rfl⟩

theorem partial_square (x : W) (t : N) :
    ∃ k : ℤ, square x (2*t) = x t * x t + 2*k := by
  let w (i : N) := if i.val < (2*t-i).val then x i * x (2*t-i) else 0
  have aux (i : N) : x i * x (2*t-i) =
      (if i=t then x t * x t else 0) + (w i + w (2*t-i)) := by
    have p : 2*t-(2*t-i) = i := sub_sub_cancel _ _
    by_cases c : i=t
    · subst i
      simp [w,show 2*t-t=t by ring]
    have v : i.val ≠ (2*t-i).val := by
      intro eq
      have e := ZMod.val_injective 111 eq
      apply c
      apply two_unit.mul_left_cancel
      rw [two_mul, ← eq_sub_iff_add_eq.mp e]
    rcases lt_or_gt_of_ne v with h|h
    · simp [w,p,c,h,not_lt_of_ge h.le]
    · simp [w,p,c,h,not_lt_of_ge h.le]
      exact mul_comm _ _
  refine ⟨∑ i, w i, ?_⟩
  have rev : (∑ i, w (2*t-i)) = ∑ i, w i := by
    let e : N ≃ N := ⟨fun i => 2*t-i,fun i => 2*t-i,fun i => sub_sub_cancel _ i,
                      fun i => sub_sub_cancel _ i⟩
    exact Equiv.sum_comp e w
  rw [square, sum_congr rfl (fun i _ => aux i), sum_add_distrib, sum_add_distrib, rev]
  simp [two_mul]

theorem diff_square (x z : W) (s : N) :
    square (fun i => x i + z i) s =
      square x s + square z s + 2*∑ i, x i * z (s-i) := by
  have cross : ∑ i, z i * x (s-i) = ∑ i, x i * z (s-i) := by
    let e : N ≃ N := ⟨fun i => s-i,fun i => s-i,fun i => sub_sub_cancel _ i,
                      fun i => sub_sub_cancel _ i⟩
    refine Fintype.sum_equiv e _ _ ?_
    intro i
    change z i*x (s-i) = x (s-i)*z (s-(s-i))
    rw [sub_sub_cancel,mul_comm]
  simp only [square, add_mul, mul_add, sum_add_distrib]
  linarith

theorem even_lift (x z : W)
    (eq : ∀ s, z s + square z s + 2*∑ i, x i * z (s-i) = 0)
    (cyc : ∀ t, z t + z (10*t) + z (10*(10*t)) = 0)
    (bd : ∀ t, -3 ≤ z t ∧ z t ≤ 3) :
    ∀ t, z t=0 := by
  have step (t : N) : z (2*t) % 2 = z t % 2 := by
    obtain ⟨k,h⟩ := partial_square z t
    have p := eq (2*t)
    have r : z t * z t % 2 = z t % 2 := by
      rw [Int.mul_emod]
      have d : z t % 2 = 0 ∨ z t % 2 = 1 := by omega
      rcases d with d|d <;> rw [d] <;> decide
    omega
  have orbit (t : N) (n : ℕ) : z (2^n*t) % 2 = z t % 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, step, ih]
  have p (t : N) : z (10*t) % 2 = z t % 2 := by
    rw [← show (2:N)^24 = 10 by decide]
    exact orbit t 24
  have even (t : N) : 2 ∣ z t := by
    have e := cyc t
    have h := p t
    have k := p (10*t)
    omega
  intro t
  have a : 4 ∣ square z t := by
    unfold square
    exact dvd_sum fun i _ => mul_dvd_mul (even i) (even (t-i))
  have b : 2 ∣ ∑ i, x i * z (t-i) :=
    dvd_sum fun i _ => dvd_mul_of_dvd_right (even (t-i)) _
  have h := eq t
  have r := bd t
  omega

theorem ten_unit : IsUnit (10:N) :=
  ⟨⟨10,100,by decide,by decide⟩,rfl⟩

theorem inv (x : W) (h : ∀ i, corr x (10*i) = corr x i)
    (e : ∀ i, x i + x (-i) = 3 - (if i=0 then 1 else 0))
    (bd : ∀ i, 0 ≤ x i ∧ x i ≤ 3) : Fixed x 10 := by
  let z := fun i => x (10*i)-x i
  have eq (s : N) : corr x (-s) =
      3 * (∑ i, x i) - x s - square x s := by
    have a (i : N) : x i * x (i + -s) =
        3*x i - (if i=s then x s else 0) - x i * x (s-i) := by
      have g := e (s-i)
      rw [neg_sub] at g
      by_cases c : i=s
      · subst i
        simp only [sub_self, if_true, add_neg_cancel] at g ⊢
        linarith [congrArg (x s * ·) g]
      · simp only [sub_eq_zero, Ne.symm c, c, if_false] at g ⊢
        rw [← sub_eq_add_neg]
        linarith [congrArg (x i * ·) g]
    rw [corr, sum_congr rfl (fun i _ => a i), sum_sub_distrib, sum_sub_distrib,
        ← mul_sum, square]
    simp
  have sq (s : N) : square x (10*s) = square (fun i => x i + z i) s := by
    unfold square
    symm
    refine Fintype.sum_equiv (Units.mulLeft ten_unit.unit) _ _ ?_
    intro i
    simp [z, Units.mulLeft_apply, ten_unit.unit_spec, mul_sub]
  have target : ∀ s, z s + square z s + 2*∑ i, x i*z (s-i) = 0 := by
    intro s
    have k := h (-s)
    rw [mul_neg, eq, eq, sq, diff_square] at k
    rw [show z s = x (10*s) - x s by rfl]
    linarith
  have cyc : ∀ t, z t + z (10*t) + z (10*(10*t)) = 0 := by
    intro t
    have a : 10*(10*(10*t)) = t := by
      rw [← mul_assoc, ← mul_assoc, show ((10:N)*10)*10 = 1 by decide, one_mul]
    simp only [z,a]
    ring
  intro i
  exact sub_eq_zero.mp (even_lift x z target cyc
    (by intro t; unfold z; have e1 := bd t; have e2 := bd (10*t); omega) i)

def negs (a : W) : W := fun i => (3-a i)/2

theorem encode_value (a : W) (ha : ∀ i, a i = -3 ∨ a i = -1 ∨ a i = 1 ∨ a i = 3) (i : N) :
    a i = 3 - 2*negs a i ∧ 0 ≤ negs a i ∧ negs a i ≤ 3 := by
  unfold negs
  have e := ha i
  omega

theorem corr_negs (a : W) (ha : ∀ i, a i = -3 ∨ a i = -1 ∨ a i = 1 ∨ a i = 3)
    (s : N) : corr a s =
      4*corr (negs a) s - 12*(∑ i, negs a i) + 999 := by
  have eq : corr a s = ∑ i, (4*(negs a i*negs a (i+s))
        - 6*negs a i - 6*negs a (i+s) + 9) := by
    unfold corr
    apply sum_congr rfl
    intro i _
    conv_lhs => rw [(encode_value a ha i).1, (encode_value a ha (i+s)).1]
    ring
  have tr : (∑ i, negs a (i+s)) = ∑ i, negs a i :=
    Equiv.sum_comp (Equiv.addRight s) (negs a)
  rw [eq, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
      ← mul_sum, ← mul_sum, tr]
  simp only [corr, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem transfer {a b : W} (h : Relaxation a b)
    (ha : ∀ i, a i + a (-i) = if i=0 then 2 else 0)
    (hb : Fixed b 10) : Fixed a 10 := by
  have cb (s : N) : corr b (10*s) = corr b s := by
    unfold corr
    symm
    refine Fintype.sum_equiv (Units.mulLeft ten_unit.unit) _ _ ?_
    intro i
    change b i * b (i+s) = b (↑ten_unit.unit * i) * b (↑ten_unit.unit * i + 10*s)
    rw [ten_unit.unit_spec, ← mul_add, hb i, hb (i+s)]
  have al := (h.1 a (by simp)).2
  have cn (s : N) : corr (negs a) (10*s) = corr (negs a) s := by
    have t := h.2 (10*s)
    have p := h.2 s
    have z : 10*s=0 ↔ s=0 := by
      conv_lhs => rhs; rw [← mul_zero (10:N)]
      exact ⟨ten_unit.mul_left_cancel,fun e => congrArg (10*·) e⟩
    simp only [z, cb, corr_negs a al] at t
    rw [corr_negs a al] at p
    linarith
  have skew (i : N) : negs a i + negs a (-i) = 3 - (if i=0 then 1 else 0) := by
    have k := ha i
    have u := (encode_value a al i).1
    have v := (encode_value a al (-i)).1
    split <;> split_ifs at k <;> omega
  have fixed := inv _ cn skew (fun i => (encode_value a al i).2)
  intro i
  have u := (encode_value a al i).1
  have v := (encode_value a al (10*i)).1
  rw [fixed i] at v
  linarith

end Legendre.SkewTransfer
