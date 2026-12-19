import BatchTable

/-!
Bounds for the ends of the sequence of matching steps.
The leaf estimate removes the multinomial of signatures because
the leaf ordering is prescribed. A separate integer bound controls
the cost of avoiding the spare ranks.
-/
namespace C7.Batch
open C7.Pool
set_option maxHeartbeats 4500000

theorem single_term (a b i j : Nat) :
    bin i j * (a^i*b^j) ≤ (a+b)^(i+j) := by
  rw [← expand]
  exact max_le_total (i+j) (term a b) i j rfl

theorem multi_bound (l : List Nat) : multi l ≤ l.length ^ l.sum := by
  induction l with
  | nil => simp [multi]
  | cons i l ih =>
    rw [multi,List.length_cons,List.sum_cons]
    have h := single_term 1 l.length i l.sum
    rw [Nat.one_pow,Nat.one_mul,Nat.add_comm 1] at h
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) h

theorem bin_pos (a b : Nat) : 0 < bin a b := by
  apply Nat.pos_of_ne_zero
  intro h
  have q := bin_fac a b
  rw [h,Nat.zero_mul] at q
  have := fac_pos (a+b)
  omega

def prices (ps : List Bucket) := (ps.map Bucket.prices).prod

theorem fees_ge (ps : List Bucket) : prices ps ≤ fees ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    change p.prices * prices ps ≤ (p.ways * p.prices) * fees ps
    have y : 1 ≤ p.ways := bin_pos _ _
    exact Nat.mul_le_mul (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right _ y)) ih

theorem leaf {s : List Row} {ps : List Bucket} {W D R f g : Nat}
    (size : (amounts s).sum = W)
    (h : (g*R)^W * fees ps ≤
        (W+1)^(s.length + classes s) * f^W * D^(places ps) *
          multi (amounts s) * ways s) :
    (g*R)^W * prices ps ≤
      (W+1)^(s.length + classes s) * (f*s.length)^W *
        D^(places ps) * ways s := by
  have q := multi_bound (amounts s)
  rw [size, show (amounts s).length = s.length by simp [amounts]] at q
  calc
    _ ≤ (g*R)^W * fees ps := Nat.mul_le_mul_left _ (fees_ge _)
    _ ≤ _ := h
    _ ≤ (W+1)^(s.length + classes s) * f^W * D^(places ps) *
        s.length^W * ways s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ q)
    _ = _ := by rw [Nat.mul_pow f]; ac_rfl

/-- A discrete one-step estimate, with no use of logarithms. -/
theorem decrease (t j : Nat) :
    (t+1)^(j+1) ≤ (t+1)*t^j + j*(t+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ ≤ ((t+1)*t^j+j*(t+1)^j) * (t+1) := by
        rw [Nat.pow_succ (t+1) (j+1)]
        exact Nat.mul_le_mul_right _ ih
      _ = (t+1)*t^(j+1) + (j*(t+1)^(j+1) + (t+1)*t^j) := by
        rw [Nat.add_mul, Nat.mul_add ((t+1)*t^j), Nat.mul_one, Nat.pow_succ,
          Nat.pow_succ]
        ac_rfl
      _ ≤ (t+1)*t^(j+1) + (j*(t+1)^(j+1) + (t+1)*(t+1)^j) :=
        Nat.add_le_add_left (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)) _) _
      _ = _ := by rw [Nat.succ_mul j, show (t+1)^(j+1) = (t+1)*(t+1)^j from Nat.pow_succ']

theorem doubling {t j : Nat} (h : 2*j ≤ t) : (t+1)^j ≤ 2*t^j := by
  have q := decrease t j
  rw [Nat.pow_succ'] at q
  apply Nat.le_of_mul_le_mul_left (c:=t+1) _ (Nat.succ_pos t)
  have lo : 2*(j*(t+1)^j) ≤ (t+1)*(t+1)^j := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_trans h (Nat.le_succ _))
  rw [show (t+1)*(2*t^j) = 2*((t+1)*t^j) by ac_rfl]
  omega

theorem spare {a m r : Nat} (pos : 0 < r) (fit : a ≤ 2*r*m) :
    bin a m ≤ (16*r)^m := by
  let t := 2*r
  have tp : 0 < t := Nat.mul_pos (by decide) pos
  have rem : a + m ≤ r * (3*m) := by
    have hm : m ≤ r*m := Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right _ pos)
    rw [Nat.mul_assoc] at fit
    rw [← Nat.mul_assoc r, Nat.mul_comm r 3, Nat.mul_assoc]
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le rem
  have lo : bin a m * t^a ≤ (t+1)^(a+m) := by
    simpa using single_term t 1 a m
  have hi : (t+1)^r ≤ 2*t^r := doubling (Nat.le_refl _)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos tp (n:=a+d))
  calc
    _ = (bin a m * t^a) * t^d := by rw [Nat.pow_add,Nat.mul_assoc]
    _ ≤ (t+1)^(a+m) * (t+1)^d :=
      Nat.mul_le_mul lo (Nat.pow_le_pow_left (Nat.le_succ _) _)
    _ = ((t+1)^r)^(3*m) := by rw [← Nat.pow_add, ← hd, Nat.pow_mul]
    _ ≤ (2*t^r)^(3*m) := Nat.pow_le_pow_left hi _
    _ = _ := by
      rw [Nat.mul_pow,← Nat.pow_mul t,hd,Nat.pow_mul 2,
        show 16*r = 2^3 * t by unfold t; omega,
        Nat.mul_pow (2^3) t m,show a+m+d = m+(a+d) by omega,Nat.pow_add t m (a+d)]
      ac_rfl

#print axioms C7.Batch.multi_bound
#print axioms C7.Batch.leaf
#print axioms C7.Batch.doubling
#print axioms C7.Batch.spare
end C7.Batch
