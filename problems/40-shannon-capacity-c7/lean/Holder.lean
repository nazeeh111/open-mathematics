import Mean

/-!
Hölder's inequality at all positive rational weights, with exponents
cleared. The proof works over natural numbers. No extraction of roots
or evaluation of real functions is involved.
-/
namespace C7.Energy

set_option maxHeartbeats 3000000

private theorem copies (n v : Nat) :
    (List.replicate n v).sum = n*v ∧ (List.replicate n v).prod = v^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.sum_cons, List.prod_cons, ih.1, ih.2,
        Nat.succ_mul, Nat.pow_succ]
    exact ⟨Nat.add_comm _ _, Nat.mul_comm _ _⟩

theorem young (k l x y : Nat) :
    (k+l)^(k+l) * (x^k * y^l) ≤ (k*x + l*y)^(k+l) := by
  let w := List.replicate k ((k+l)*x) ++ List.replicate l ((k+l)*y)
  have len : w.length = k+l := by simp [w]
  have add : w.sum = (k*x+l*y)*w.length := by
    rw [len]
    change (List.replicate k _ ++ List.replicate l _).sum = _
    rw [List.sum_append, (copies _ _).1, (copies _ _).1, Nat.add_mul (k*x) (l*y)]
    congr 1 <;> ac_rfl
  have mul : w.prod = (k+l)^(k+l)*(x^k*y^l) := by
    change (List.replicate k _ ++ List.replicate l _).prod = _
    rw [List.prod_append, (copies _ _).2, (copies _ _).2,
        Nat.mul_pow, Nat.mul_pow, Nat.pow_add]
    ac_rfl
  have t := C7.Mean.amgm (k*x+l*y) w (Nat.le_of_eq add)
  rwa [len,mul] at t

variable {ι : Type}

def sum (r : List ι) (f : ι → Nat) : Nat := (r.map f).sum

theorem sum_cons (i : ι) (r : List ι) (f : ι → Nat) :
    sum (i::r) f = f i + sum r f := by simp [sum]

theorem sum_add (r : List ι) (f g : ι → Nat) :
    sum r (fun i => f i + g i) = sum r f + sum r g := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    rw [sum_cons, sum_cons i r f, sum_cons i r g, ih]
    omega

theorem sum_mul (r : List ι) (a : Nat) (f : ι → Nat) :
    sum r (fun i => a*f i) = a*sum r f := by
  induction r with
  | nil => simp [sum]
  | cons i r ih =>
    rw [sum_cons, sum_cons i r f, ih, Nat.mul_add]

theorem mem_le_sum {i : ι} {r : List ι} (f : ι → Nat) (hi : i ∈ r) :
    f i ≤ sum r f := by
  induction r with
  | nil => simp at hi
  | cons j r ih =>
    rw [sum_cons]
    rcases List.mem_cons.mp hi with h|h
    · rw [h]
      omega
    · have := ih h
      omega

private theorem strict_sum (r : List ι) (x y : ι → Nat) (a b : Nat)
    (h : ∀ i ∈ r, 0 < y i → a*y i < b*x i) :
    a*sum r y ≤ b*sum r x ∧
    (0 < sum r y → a*sum r y < b*sum r x) := by
  induction r with
  | nil => simp [sum]
  | cons i r ih =>
    obtain ⟨le,lt⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    have hi := h i (by simp)
    rw [sum_cons, sum_cons i r x, Nat.mul_add, Nat.mul_add b]
    by_cases z : y i = 0
    · rw [z,Nat.mul_zero]
      omega
    · have hh := hi (by omega)
      omega

theorem holder (r : List ι) (x y z : ι → Nat) {k l : Nat}
    (hk : 0 < k) (hl : 0 < l)
    (h : ∀ i ∈ r, z i ^ (k+l) ≤ x i ^ k * y i ^ l) :
    sum r z ^ (k+l) ≤ sum r x ^ k * sum r y ^ l := by
  let A := sum r x
  let B := sum r y
  let C := sum r z
  let D := (k+l)*A*B
  let d := fun i => k*(B*x i) + l*(A*y i)
  have hn : 0 < k+l := by omega
  change C^(k+l) ≤ A^k * B^l
  by_cases ce : C = 0
  · rw [ce,Nat.zero_pow hn]
    omega
  have hd : sum r d = D := by
    unfold d
    rw [sum_add, sum_mul r k, sum_mul r l, sum_mul r B, sum_mul r A]
    change k*(B*A)+l*(A*B) = (k+l)*A*B
    rw [Nat.add_mul,Nat.add_mul]
    congr 1 <;> ac_rfl
  have pivot : ∃ i ∈ r, 0 < z i ∧ C*d i ≤ D*z i := by
    apply Classical.byContradiction
    intro no
    have st := (strict_sum r d z D C (fun i hi hz =>
      Nat.lt_of_not_le (fun ht => no ⟨i,hi,hz,ht⟩))).2 (Nat.pos_of_ne_zero ce)
    rw [hd, Nat.mul_comm C] at st
    exact (Nat.lt_irrefl _) st
  obtain ⟨i,hi,hz,hp⟩ := pivot
  have xp : 0 < x i := by
    have hx := h i hi
    have pos : 0 < z i ^ (k+l) := Nat.pow_pos hz
    by_cases q : x i = 0
    · rw [q,Nat.zero_pow hk,Nat.zero_mul] at hx
      omega
    · omega
  have yp : 0 < y i := by
    have hy := h i hi
    have pos : 0 < z i ^ (k+l) := Nat.pow_pos hz
    by_cases q : y i = 0
    · rw [q,Nat.zero_pow hl,Nat.mul_zero] at hy
      omega
    · omega
  have ha : 0 < A := Nat.lt_of_lt_of_le xp (mem_le_sum x hi)
  have hb : 0 < B := Nat.lt_of_lt_of_le yp (mem_le_sum y hi)
  let L := (k+l)^(k+l) * (B^k * A^l) * (z i)^(k+l)
  have pos : 0 < L :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hn)
      (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos ha))) (Nat.pow_pos hz)
  apply Nat.le_of_mul_le_mul_left (c:=L) _ pos
  have step : L ≤ (d i)^(k+l) := by
    apply Nat.le_trans _ (young k l (B*x i) (A*y i))
    unfold L
    rw [Nat.mul_pow B, Nat.mul_pow A]
    calc
      _ ≤ (k+l)^(k+l)*(B^k*A^l)*(x i^k*y i^l) := Nat.mul_le_mul_left _ (h i hi)
      _ = _ := by ac_rfl
  calc
    _ ≤ d i^(k+l)*C^(k+l) := Nat.mul_le_mul_right _ step
    _ = (C*d i)^(k+l) := by rw [Nat.mul_pow, Nat.mul_comm]
    _ ≤ (D*z i)^(k+l) := Nat.pow_le_pow_left hp _
    _ = L*(A^k*B^l) := by
      unfold D L
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.pow_add A, Nat.pow_add B]
      ac_rfl

#print axioms C7.Energy.holder

end C7.Energy
