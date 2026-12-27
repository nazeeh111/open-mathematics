import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic

/-!
# Incompatibility of the sector bound and the fourth moment
-/
namespace AJT.Surplus

private lemma base {p h : ℕ} (pr : p.Prime) (hp : 7 ≤ p) (eq : p = 2*h+1) :
    p^(h+4) * h^(2*(h+4)+p-5) > p^(2*(h+4)+p-5) := by
  by_cases small : p < 23
  · have hp' : ∀ k : Fin 23, 7 ≤ k.val → k.val.Prime →
        k.val = 7 ∨ k.val = 11 ∨ k.val = 13 ∨ k.val = 17 ∨ k.val = 19 := by decide +kernel
    have := hp' ⟨p,small⟩ hp pr
    change p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 at this
    have he : h = p/2 := by omega
    rw [he]
    clear eq
    rcases this with h7|h11|h13|h17|h19 <;> subst p <;> norm_num
  have lp : 23 ≤ p := by omega
  have lh : 11 ≤ h := by omega
  have mono : 11*p ≤ 23*h := by omega
  have e : p^4 < p*h^4 := by
    have t := Nat.pow_le_pow_left mono 4
    rw [mul_pow,mul_pow] at t
    have b : 23^4 < 11^4*p := lt_of_lt_of_le (by norm_num : (23:ℕ)^4 < 11^4*23)
      (Nat.mul_le_mul_left _ lp)
    have z := t.trans_lt (Nat.mul_lt_mul_of_pos_right b (pow_pos (by omega : 0 < h) 4))
    rw [mul_assoc] at z
    exact Nat.lt_of_mul_lt_mul_left z
  let m := 2*(h+4)+p-5
  have mp : 0 < m := by unfold m; omega
  have z := Nat.pow_lt_pow_left e (show m ≠ 0 by omega)
  rw [mul_pow,← pow_mul,← pow_mul] at z
  have w : p^m ≤ p^(4*(h+4)) := Nat.pow_le_pow_right (by omega) (by unfold m; omega)
  have a := z.trans_le (Nat.mul_le_mul_right _ w)
  rw [mul_comm 4 m,pow_mul, mul_comm 4 (h+4),
    pow_mul p (h+4),pow_mul h m,← mul_pow] at a
  exact lt_of_not_ge fun le => (not_le_of_gt a) (Nat.pow_le_pow_left le 4)

theorem incompatible {p h m n : ℕ} (pr : p.Prime) (hp : 7 ≤ p)
    (eq : p = 2*h+1) (mom : 2*p+2 ≤ m) (sz : m+4 ≤ 2*n+p)
    (sector : p^n * h^(m-1) ≤ p^(m-1)) : False := by
  have low : h+4 ≤ n := by omega
  have pos : 0 < p := by omega
  have hh : p < h^2 := by nlinarith [show 3 ≤ h by omega]
  have go : ∀ j : ℕ, h+4 ≤ j →
      p^(2*j+p-5) < p^j * h^(2*j+p-5) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact base pr hp eq
    | succ k hk ih =>
      have next : 2*(k+1)+p-5 = (2*k+p-5)+2 := by omega
      rw [next,pow_add,pow_add h,pow_succ p k]
      have step := Nat.mul_lt_mul_of_pos_right ih (pow_pos pos 2)
      apply step.trans_le
      have t := Nat.mul_le_mul_left (p^k * h^(2*k+p-5)) (Nat.mul_le_mul_left p hh.le)
      rw [pow_two p]
      convert t using 1
      ring
  have l : h ≤ p := by omega
  have extra := Nat.pow_le_pow_left l (2*n+p-5-(m-1))
  have large := Nat.mul_le_mul sector extra
  rw [mul_assoc,← pow_add,← pow_add,Nat.add_sub_of_le (show m-1 ≤ 2*n+p-5 by omega)] at large
  exact not_le_of_gt (go n low) large

#print axioms incompatible
end AJT.Surplus
