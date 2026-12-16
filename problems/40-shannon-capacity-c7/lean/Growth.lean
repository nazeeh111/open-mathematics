import Reuse

/-! Finite comparison by induction over the actual number of blocks.
No limiting operation, logarithm or floating point arithmetic is used. -/
namespace Seven.Template
set_option maxHeartbeats 2000000

variable {d a b c L E k : Nat} {s : Rows} {f : Nat → Nat}

theorem subtotal
    (len : ∀ u ∈ s, u.length = d)
    (lower : ∀ u ∈ s, (L+(k+free u))*a^(k+free u) ≤ E*f (k+free u)*b^(k+free u)) :
    (L+k)*a^k*score a b s ≤ E*total s k f*b^(d+k) := by
  induction s with
  | nil => simp [score,total]
  | cons u s ih =>
    have tail := ih (fun z hz => len z (List.mem_cons_of_mem u hz))
      (fun z hz => lower z (List.mem_cons_of_mem u hz))
    have bound := lower u (List.mem_cons_self ..)
    have length := len u (List.mem_cons_self ..)
    have lim := free_le u
    have shift : d+k = k+free u+(u.length-free u) := by omega
    change (L+k)*a^k*(price a b u + score a b s) ≤ E*(f (k+free u) + total s k f)*b^(d+k)
    rw [Nat.mul_add, Nat.mul_add E, Nat.add_mul (E*f _)]
    apply Nat.add_le_add _ tail
    calc
      _ = (L+k)*a^(k+free u)*b^(u.length-free u) := by
        unfold price
        rw [Nat.pow_add]
        ac_rfl
      _ ≤ (L+(k+free u))*a^(k+free u)*b^(u.length-free u) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ ≤ E*f (k+free u)*b^(k+free u)*b^(u.length-free u) := Nat.mul_le_mul_right _ bound
      _ = _ := by rw [Nat.mul_assoc (E*f _), ← Nat.pow_add, ← shift]

theorem linear_bound (hs : good d s) (short : ∀ u ∈ s, free u < d)
    (base : ∀ n, n < d → f n = c^n) (step : ∀ n, f (d+n) = total s n f)
    (pos : 0<c*b) (order : c*b ≤ a) (lp : 0<L)
    (init : (L+d)*a^d ≤ E*(c*b)^d)
    (grow : (L+d)*a^d ≤ L*score a b s)
    (n : Nat) : (L+n)*a^n ≤ E*f n*b^n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases little : n < d
    · rw [base n little,Nat.mul_assoc,← Nat.mul_pow]
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := d-n) pos)
      rw [Nat.mul_assoc E,← Nat.pow_add,Nat.add_sub_of_le (by omega : n≤d)]
      apply Nat.le_trans _ init
      rw [Nat.mul_assoc (L+n)]
      have cmp : a^n * (c*b)^(d-n) ≤ a^d := by
        have u := Nat.mul_le_mul_left (a^n) (Nat.pow_le_pow_left order (d-n))
        rwa [← Nat.pow_add,Nat.add_sub_of_le (by omega : n≤d)] at u
      exact Nat.mul_le_mul (by omega) cmp
    obtain ⟨k,rfl⟩ : ∃ k, n = d+k := ⟨n-d, by omega⟩
    have unit : a^d ≤ score a b s := by
      apply Nat.le_of_mul_le_mul_left _ lp
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : L ≤ L+d)) grow
    have pay : (L+(d+k))*a^d ≤ (L+k)*score a b s := by
      rw [← Nat.add_assoc,Nat.add_mul,Nat.add_mul L k]
      exact Nat.add_le_add grow (Nat.mul_le_mul_left _ unit)
    rw [step]
    apply Nat.le_trans _ (subtotal hs.1 (k := k) (fun u hu =>
      ih (k+free u) (by have := short u hu; omega)))
    rw [Nat.pow_add,← Nat.mul_assoc,Nat.mul_right_comm (L+k)]
    exact Nat.mul_le_mul_right _ pay

theorem strict (hs : good d s) (short : ∀ u ∈ s, free u < d)
    (base : ∀ n, n < d → f n = c^n) (step : ∀ n, f (d+n) = total s n f)
    (pos : 0<c*b) (order : c*b ≤ a) (lp : 0<L)
    (init : (L+d)*a^d ≤ E*(c*b)^d)
    (grow : (L+d)*a^d ≤ L*score a b s) :
    a^E < f E*b^E := by
  have h := linear_bound hs short base step pos order lp init grow E
  have large := Nat.mul_pos lp (Nat.pow_pos (n:=E) (Nat.lt_of_lt_of_le pos order))
  rw [Nat.add_mul, Nat.mul_assoc E] at h
  apply Nat.lt_of_mul_lt_mul_left (a:=E)
  omega

end Seven.Template
