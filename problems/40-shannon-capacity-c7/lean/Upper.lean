import Maximum
import CycleKernel

/-!
An all-length bound. All parameters are integers, so even the final
36-place rational comparison requires no numerical approximation by the kernel.
-/
namespace C7.Lovasz
set_option maxHeartbeats 2000000

private def power (a b : Int) : (d : Nat) → (Fin d → V) → (Fin d → V) → Int
  | 0, _, _ => 1
  | d+1, u, v =>
      entry a b (u 0) (v 0) * power a b d (fun i => u i.succ) (fun i => v i.succ)

private theorem ppow {a : Int} (ha : 0 < a) (d : Nat) : 0 < a ^ d := by
  induction d with
  | zero => simp
  | succ d h => rw [Int.pow_succ]; exact Int.mul_pos h ha

private theorem power_diag (a b : Int) (d : Nat) (u : Fin d → V) :
    power a b d u u = (2*a)^d := by
  induction d with
  | zero => simp [power]
  | succ d h =>
    rw [power,diagonal,h,Int.pow_succ,Int.mul_comm]

private theorem power_zero (a b : Int) (d : Nat) (u v : Fin d → V)
    (h : ∃ k, apart (u k) (v k)) : power a b d u v = 0 := by
  induction d with
  | zero => exact Fin.elim0 h.choose
  | succ d ih =>
    obtain ⟨i,hi⟩ := h
    rw [power]
    by_cases e : i.val = 0
    · have h0 : i = 0 := Fin.ext e
      rw [h0] at hi
      rw [vanishes _ _ _ _ hi, Int.zero_mul]
    · let j : Fin d := ⟨i.val-1,by omega⟩
      have h0 : i = j.succ := Fin.ext (show i.val = i.val-1+1 by omega)
      rw [h0] at hi
      rw [ih _ _ ⟨j,hi⟩,Int.mul_zero]

private theorem tensor {a b : Int} (hb : 0 < b)
    (h : Positive (fun i j => entry a b i j - 2*b)) (d : Nat) :
    Positive (fun u v => power a b d u v - (2*b)^d) := by
  induction d with
  | zero =>
    simp only [power, Int.pow_zero, Int.sub_self]
    exact Positive.constant 0 (by decide)
  | succ d ih =>
    let tail (u : Fin (d+1) → V) : Fin d → V := fun i => u i.succ
    let lead (u : Fin (d+1) → V) := u 0
    have h0 := h.restrict lead
    have h1 := ih.restrict tail
    have h2 : Positive (fun i j => power a b d (tail i) (tail j)) := by
      have pc : Positive (fun _ _ : (Fin (d+1) → V) => (2*b)^d) :=
        Positive.constant _ (Int.le_of_lt (ppow (by omega) d))
      simpa only [Int.sub_add_cancel] using Positive.add h1 pc
    have eq : (fun i j => power a b (d+1) i j - (2*b)^(d+1)) =
        (fun i j => (entry a b (lead i) (lead j)-2*b)*power a b d (tail i) (tail j)
                  + 2*b*(power a b d (tail i) (tail j)-(2*b)^d)) := by
      funext i j
      rw [power, Int.pow_succ]
      unfold lead tail
      grind
    rw [eq]
    exact Positive.add (Positive.product h0 h2) (Positive.scale _ (by omega) h1)

private theorem cancel_positive {c x : Int} (hc : 0 < c) (h : 0 ≤ c*x) : 0 ≤ x := by
  by_cases t : 0 ≤ x
  · exact t
  · have u := Int.mul_neg_of_pos_of_neg hc (Int.not_le.mp t)
    omega

theorem code_bound {a b : Int} (hb : 0 < b) (lo : 3*b < a) (hi : a ≤ 7*b)
    (hc : 0 ≤ cubic a b) {d m : Nat} (h : Code m d) :
    (m : Int) * b^d ≤ a^d := by
  obtain ⟨f,hf⟩ := h
  have pm := ((tensor hb (centered hb lo hi hc) d).restrict f).matrix_sum
  have eval (i j : Fin m) :
      power a b d (f i) (f j) = if i=j then (2*a)^d else 0 := by
    by_cases e : i=j
    · subst j
      simp [power_diag]
    · rw [ite_eq_right e]
      exact power_zero _ _ _ _ _ (hf i j e)
  simp only [eval, total_sub, total_const, total_diag] at pm
  by_cases e : 0 < (m : Int)
  · rw [← Int.mul_sub] at pm
    have q := cancel_positive e pm
    have eq : (2*a)^d - (m : Int)*(2*b)^d = 2^d * (a^d - (m : Int)*b^d) := by
      rw [Int.mul_pow, Int.mul_pow]
      grind
    rw [eq] at q
    have r := cancel_positive (ppow (by decide) d) q
    omega
  · have em : (m : Int) = 0 := by omega
    have ha : 0 < a^d := ppow (by omega) _
    rw [em,Int.zero_mul]
    omega

theorem all_powers {a b : Nat} (hb : 0 < b) (lo : 3*b < a) (hi : a ≤ 7*b)
    (hc : 0 ≤ cubic a b) (d : Nat) : alpha d * b^d ≤ a^d := by
  have t := code_bound (a := a) (b := b) (by omega) (by omega) (by omega) hc
    (attained d)
  rw [← Int.natCast_pow, ← Int.natCast_pow, ← Int.natCast_mul] at t
  omega

def upper : Nat := 3317667207394095392733208298072381372

theorem upper_bracket :
    cubic (upper-1 : Nat) (10^36 : Nat) < 0 ∧
    0 < cubic upper (10^36 : Nat) := by decide +kernel

theorem ceiling (d : Nat) : alpha d * (10^36)^d ≤ upper^d :=
  all_powers (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Int.le_of_lt upper_bracket.2) d

#print axioms C7.Lovasz.all_powers
#print axioms C7.Lovasz.upper_bracket
#print axioms C7.Lovasz.ceiling

end C7.Lovasz
