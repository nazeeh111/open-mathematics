import Prophet58.MeshCuts

/-! Integer inequalities at a bounded number of knots.
The direction of a lower certificate is opposite to the direction
of the test on the new knot. -/
namespace Prophet58.Mesh.Check
noncomputable section

def S : ℕ := 1000000

def decode (u : ℕ) := (u:ℝ) / S

def input (m a u : ℕ) := (m+2)*S*u^(m+1)+a*S^(m+1)
def output (m v : ℕ) := (m+1)*v^(m+2)

def low (m a : ℕ) : ℕ → List ℕ → Bool
  | u, [] => u==S
  | u, v :: vs => decide (input m a u ≤ output m v) && low m a v vs

def high (m a : ℕ) : ℕ → List ℕ → Bool
  | u, [] => u==S
  | u, v :: vs => decide (output m v ≤ input m a u) && high m a v vs

def certify (m l r : ℕ) (xs ys : List ℕ) : Bool :=
  decide (xs.length=m+2 ∧ ys.length=m+2) && low m l 0 xs && high m r 0 ys

variable {m u v l r i : ℕ} {a : ℝ}

theorem s_pos : 0 < (S:ℝ) := by norm_num [S]
theorem zero : decode 0 = 0 := by simp [decode]
theorem one : decode S = 1 := div_self s_pos.ne'
theorem nn (v : ℕ) : 0 ≤ decode v := div_nonneg (Nat.cast_nonneg v) s_pos.le

theorem left (m l u : ℕ) : ((m:ℝ)+2)*decode u^(m+1)+decode l =
    (input m l u:ℝ)/(S:ℝ)^(m+2) := by
  rw [input,decode,decode,div_pow,pow_succ _ (m+1)]
  push_cast
  have h := s_pos
  field_simp
  ring

theorem right (m v : ℕ) : ((m:ℝ)+1)*decode v^(m+2) =
    (output m v:ℝ)/(S:ℝ)^(m+2) := by
  rw [output,decode,div_pow]
  push_cast
  rw [mul_div_assoc]

theorem low_step (e : input m l u ≤ output m v) :
    ((m:ℝ)+2)*decode u^(m+1)+decode l ≤ ((m:ℝ)+1)*decode v^(m+2) := by
  rw [left,right]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (pow_nonneg s_pos.le _)

theorem high_step (e : output m v ≤ input m r u) :
    ((m:ℝ)+1)*decode v^(m+2) ≤ ((m:ℝ)+2)*decode u^(m+1)+decode r := by
  rw [left,right]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (pow_nonneg s_pos.le _)

variable (C : Cuts m a) {xs ys : List ℕ}

theorem bound_low (en : i+xs.length=m+2) (ex : low m l u xs = true)
    (e : C.y i ≤ decode u) (v : C.y i = decode u → i = 0) :
    decode l ≤ a := by
  induction xs generalizing i u with
  | nil =>
    simp only [low,beq_iff_eq] at ex
    simp only [List.length_nil,Nat.add_zero] at en
    have := v (by rw [en,C.right,ex,one])
    omega
  | cons w ws ih =>
    rw [low,Bool.and_eq_true,decide_eq_true_eq] at ex
    rw [List.length_cons] at en
    have g : i ≤ m+1 := by omega
    by_contra! bad
    have z := pow_le_pow_left₀ (show 0 ≤ C.y i from C.left.ge.trans (C.ordered (Nat.zero_le _)))
      e (m+1)
    have q : C.y (i+1) < decode w := by
      by_contra! h
      have a₁ := mul_le_mul_of_nonneg_left z (show (0:ℝ) ≤ m+2 by positivity)
      have a₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nn w) h (m+2))
        (show (0:ℝ) ≤ m+1 by positivity)
      linarith only [low_step ex.1,C.next i g,bad,a₁,a₂]
    exact (not_le.mpr bad) (ih (by omega) ex.2 q.le (fun t => False.elim (q.ne t)))

theorem bound_high (en : i+ys.length=m+2) (ex : high m r u ys = true)
    (e : decode u ≤ C.y i) (v : C.y i = decode u → i = 0) :
    a ≤ decode r := by
  induction ys generalizing i u with
  | nil =>
    simp only [high,beq_iff_eq] at ex
    simp only [List.length_nil,Nat.add_zero] at en
    have := v (by rw [en,C.right,ex,one])
    omega
  | cons w ws ih =>
    rw [high,Bool.and_eq_true,decide_eq_true_eq] at ex
    rw [List.length_cons] at en
    have g : i ≤ m+1 := by omega
    by_contra! bad
    have z := pow_le_pow_left₀ (nn u) e (m+1)
    have q : decode w < C.y (i+1) := by
      by_contra! h
      have h₁ := C.left.ge.trans (C.ordered (Nat.zero_le (i+1)))
      have a₁ := mul_le_mul_of_nonneg_left z (show (0:ℝ) ≤ m+2 by positivity)
      have a₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h (m+2))
        (show (0:ℝ) ≤ m+1 by positivity)
      linarith only [high_step ex.1,C.next i g,bad,a₁,a₂]
    exact (not_le.mpr bad) (ih (by omega) ex.2 q.le (fun t => False.elim (q.ne' t)))

theorem bracket (B : Boundary (m+2) a) (h : certify m l r xs ys = true) :
    decode l ≤ a ∧ a ≤ decode r := by
  obtain ⟨D⟩ := knots B
  simp only [certify,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨bound_low D (i := 0) (by rw [Nat.zero_add,h.1.1.1]) h.1.2 (by rw [D.left,zero]) (fun _ => rfl),
    bound_high D (i := 0) (by rw [Nat.zero_add,h.1.1.2]) h.2 (by rw [D.left,zero]) (fun _ => rfl)⟩

end
end Prophet58.Mesh.Check
