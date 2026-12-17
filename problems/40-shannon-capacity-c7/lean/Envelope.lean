import Layer

/-! An upper ratio for a single recurrence and a comparison with
every positive finite length of that recurrence. -/
namespace C7
open Seven.Template
set_option maxHeartbeats 1600000

private theorem pay_scaled (k : Nat) (s : Histogram) (f : Nat → Nat) (b : Nat) :
    pay k s (fun i => f i * b) = pay k s f * b := by
  induction s generalizing f with
  | nil => simp [pay]
  | cons m s ih =>
    change m * (f 0 * b) + pay k s (fun i => f (k+i)*b) = pay k (m::s) f * b
    rw [ih (fun i => f (k+i)), pay, Nat.add_mul, Nat.mul_assoc]

private theorem pay_order {k : Nat} {s : Histogram} {bad f g : Nat → Nat}
    (z : pay k s bad = 0) (h : ∀ i, bad i = 0 → f i ≤ g i) :
    pay k s f ≤ pay k s g := by
  induction s generalizing bad f g with
  | nil => simp [pay]
  | cons a s ih =>
    rw [pay] at z
    rw [pay,pay]
    refine Nat.add_le_add ?_ (ih (bad:=fun i => bad (k+i)) (by omega)
      (fun i hz => h (k+i) hz))
    by_cases hb : bad 0 = 0
    · exact Nat.mul_le_mul_left _ (h _ hb)
    by_cases ha : a = 0
    · simp [ha]
    have pos := Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
    omega

theorem Realizes.envelope {k d a b : Nat} {s : Histogram} {f : Nat → Nat}
    (h : Realizes k d s f) (stop : pay k s (fun i => if i<d then 0 else 1) = 0)
    (start : 367*b^5 ≤ a^5)
    (limit : pay k s (fun i => (a^5)^i * (b^5)^(d-i)) ≤ (a^5)^d)
    (n : Nat) : f n * b^(5*n) ≤ a^(5*n) := by
  rw [Nat.pow_mul,Nat.pow_mul]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<d
    · rw [h.initial _ hn, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left start _
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
    subst n
    rw [h.step, ← pay_scaled]
    calc
      _ ≤ pay k s (fun i => ((a^5)^i * (b^5)^(d-i)) * (a^5)^r) := by
        refine pay_order stop ?_
        intro i active
        have small : i<d := by
          split at active
          · assumption
          · contradiction
        have hprev := ih (r+i) (by omega)
        change f (r+i) * (b^5)^(d+r) ≤ ((a^5)^i * (b^5)^(d-i)) * (a^5)^r
        calc
          _ = f (r+i) * (b^5)^(r+i) * (b^5)^(d-i) := by
            rw [Nat.mul_assoc, ← Nat.pow_add, show r+i+(d-i)=d+r by omega]
          _ ≤ (a^5)^(r+i) * (b^5)^(d-i) := Nat.mul_le_mul_right _ hprev
          _ = _ := by rw [Nat.pow_add]; ac_rfl
      _ ≤ ((a^5)^d) * (a^5)^r := by
        rw [pay_scaled]
        exact Nat.mul_le_mul_right _ limit
      _ = _ := (Nat.pow_add _ _ _).symm

theorem greater_than_series {k d a b e m : Nat} {s : Histogram} {f : Nat → Nat}
    (h : Realizes k d s f) (stop : pay k s (fun i => if i<d then 0 else 1) = 0)
    (start : 367*b^5 ≤ a^5)
    (limit : pay k s (fun i => (a^5)^i * (b^5)^(d-i)) ≤ (a^5)^d)
    (lower : Above a b m e) (n : Nat) (hn : 0<n) : Beats m e (f n) (5*n) := by
  have p := Nat.pow_le_pow_left (h.envelope stop start limit n) e
  have q := Nat.pow_lt_pow_left lower (show 5*n≠0 by omega)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm (5*n) e] at p
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at q
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt p q)
end C7
