import Ends

/-!
An integer alternative to the logarithmic endpoint estimate. We count
losses in bits. The exponents E and K below count the steps at the ends
of batches in copy units, and the spare places, respectively. They can
be overestimated, as for leaves and root copies.
-/
namespace C7.Budget
open C7.Batch
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 3000

theorem bin_linear (b m : Nat) :
    (b+m)*b^m ≤ b*(b+1)^m := by
  induction m with
  | zero => simp
  | succ n ih =>
    calc
      _ = ((b+n)*b^n)*b + b*b^n := by
        rw [← Nat.add_assoc, Nat.succ_mul,Nat.pow_succ, Nat.mul_assoc (b+n), Nat.mul_comm b (b^n)]
      _ ≤ (b*(b+1)^n)*b + b*(b+1)^n :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
      _ = _ := by rw [Nat.pow_succ,← Nat.mul_assoc, Nat.mul_add (_ * _),Nat.mul_one]

theorem bin_double {b : Nat} (pos : 0 < b) : 2*b^b ≤ (b+1)^b := by
  have q := bin_linear b b
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = (b+b)*b^b := by rw [← Nat.two_mul]; ac_rfl
    _ ≤ _ := q

theorem exponent {b w e : Nat} (pos : 0 < b) (enough : b*e ≤ w) :
    2^e * b^w ≤ (b+1)^w := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le enough
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.pow_mul,← Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (bin_double pos) _)
    (Nat.pow_le_pow_left (Nat.le_succ _) _)

def loss (S E K P : Nat) : Nat :=
  (S+1)^P * 19^E * (16*10^40)^K * 333^S * 4^(2100*(2*E+K+4*S))

theorem polynomial {S P b : Nat} (bits : S+1 ≤ 2^b) (budget : b*P ≤ S) :
    (S+1)^P ≤ 2^S := by
  calc
    _ ≤ (2^b)^P := Nat.pow_le_pow_left bits _
    _ = 2^(b*P) := (Nat.pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) budget

theorem losses {S E K P : Nat} (poly : (S+1)^P ≤ 2^S)
    (ends : E ≤ S) (spares : K ≤ S) :
    loss S E K P ≤ 2^(30000*S) := by
  have u := Nat.pow_le_pow_left (by decide : 19 ≤ 2^5) E
  have v := Nat.pow_le_pow_left (by decide : 16*10^40 ≤ 2^140) K
  have w := Nat.pow_le_pow_left (by decide : 333 ≤ 2^9) S
  have y := Nat.pow_le_pow_left (by decide : 4 ≤ 2^2) (2100*(2*E+K+4*S))
  have bound := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul poly u) v) w) y
  apply Nat.le_trans bound
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
      ← Nat.pow_add,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem surplus {S E K P : Nat} (pos : 0 < S) (poly : (S+1)^P ≤ 2^S)
    (ends : E ≤ S) (spares : K ≤ S) :
    2^(10^11*S) * loss S E K P * (10^12)^((10^24-1)*S)
      < (10^12+1)^((10^24-1)*S) := by
  have haveLoss := losses poly ends spares
  let e := 2*10^11*S
  have lim : 10^12*e ≤ (10^24-1)*S := by
    unfold e
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  have slack : 10^11*S+30000*S < e := by
    rw [← Nat.add_mul]
    exact Nat.mul_lt_mul_of_pos_right (by decide) pos
  apply Nat.lt_of_lt_of_le _ (exponent (by decide : 0<10^12) lim)
  apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos (by decide))
  calc
    _ ≤ 2^(10^11*S) * 2^(30000*S) := Nat.mul_le_mul_left _ haveLoss
    _ = _ := (Nat.pow_add _ _ _).symm
    _ < 2^e := Nat.pow_lt_pow_right (by decide) slack

/-- A one-million-bit bound on the table total suffices.
For the repeated tree, T is the number of leaves and S=N*T. -/
theorem scale {T S P Z b h : Nat} (total : 0 < Z) (limit : Z ≤ 2^b)
    (bits : b ≤ 1000000) (height : h ≤ 10^24) (tree : T = (10^80)^h) (main : S = 10^500 * Z * T)
    (count : P ≤ 2*10^30*10^40*T) :
    0 < S ∧ (S+1)^P ≤ 2^S := by
  have tp : 0 < T := by rw [tree]; exact Nat.pow_pos (by decide : 0 < 10^80)
  have sp : 0 < S := by rw [main]; exact Nat.mul_pos (Nat.mul_pos (by decide) total) tp
  refine ⟨sp, polynomial (b:=10^28) ?_ ?_⟩
  · have t : T ≤ 2^(320*h) := by
      rw [tree,Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    calc
      _ ≤ 2*S := by omega
      _ = 2^1 * (10^500 * Z * T) := by rw [Nat.pow_one, main]
      _ ≤ 2^1 * (2^2000 * 2^b * 2^(320*h)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (by decide) limit) t)
      _ = 2^(1+((2000+b)+320*h)) := by
        rw [← Nat.pow_add 2 2000,← Nat.pow_add 2 (2000+b),← Nat.pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      _ ≤ 10^28*(2*10^30*10^40*T) := Nat.mul_le_mul_left _ count
      _ = 10^28*(2*10^30*10^40)*T := (Nat.mul_assoc _ _ _).symm
      _ ≤ 10^500*T := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := by rw [main]; exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ total)

theorem cleared {S E K P totalGain totalWeight : Nat} (pos : 0 < S)
    (poly : (S+1)^P ≤ 2^S) (ends : E ≤ S) (spares : K ≤ S)
    (positive : 0 < totalWeight)
    (bound : (10^12+1)^((10^24-1)*S) * totalWeight ≤
      loss S E K P * (10^12)^((10^24-1)*S) * totalGain) :
    2^(10^11*S) * totalWeight < totalGain := by
  have h := surplus pos poly ends spares
  apply Nat.lt_of_mul_lt_mul_left (a:=loss S E K P * (10^12)^((10^24-1)*S))
  calc
    _ = 2^(10^11*S) * loss S E K P * (10^12)^((10^24-1)*S) * totalWeight := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right h positive
    _ ≤ _ := bound

/-- Pass the surplus to the two inequalities used by the recurrence,
with the specified length multiplier and five-letter group rate. -/
theorem recurrence {S n c b score m : Nat} (large : 10^40 ≤ m)
    (pos : 0 < S) (size : 5*n ≤ 10^28*S)
    (bp : 0 < b) (cp : 0 < c) (small : c ≤ 4*b)
    (gain : 2^(10^11*S)*(c^5)^n < score) :
    (c^5)^n ≤ score ∧
    ((c^5)^n)^(m+1) < (b^5)^n * score^m := by
  have hp : 0 < (c^5)^n := Nat.pow_pos (Nat.pow_pos cp)
  have ep := Nat.pow_pos (n:=10^11*S) (by decide : 0 < 2)
  have lo := Nat.le_trans (Nat.le_mul_of_pos_left ((c^5)^n) ep) (Nat.le_of_lt gain)
  refine ⟨lo, ?_⟩
  have ex : 2*(5*n) < 10^11*S*m := by
    calc
      _ ≤ 2*(10^28*S) := Nat.mul_le_mul_left _ size
      _ = (2*10^28)*S := (Nat.mul_assoc _ _ _).symm
      _ < (10^11*10^40)*S := Nat.mul_lt_mul_of_pos_right (by decide) pos
      _ ≤ (10^11*m)*S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ large)
      _ = _ := by ac_rfl
  have lead : (c^5)^n < (b^5)^n * (2^(10^11*S))^m := by
    calc
      _ ≤ ((4*b)^5)^n := Nat.pow_le_pow_left (Nat.pow_le_pow_left small _) _
      _ = (b^5)^n * 2^(2*(5*n)) := by
        rw [← Nat.pow_mul,Nat.mul_pow,← Nat.pow_mul, Nat.pow_mul 2 2]
        exact Nat.mul_comm _ _
      _ < (b^5)^n * 2^(10^11*S*m) :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) ex)
          (Nat.pow_pos (Nat.pow_pos bp))
      _ = _ := congrArg ((b^5)^n * ·) (Nat.pow_mul 2 (10^11*S) m)
  calc
    _ = (c^5)^n * ((c^5)^n)^m := Nat.pow_succ'
    _ < ((b^5)^n * (2^(10^11*S))^m) * ((c^5)^n)^m :=
      Nat.mul_lt_mul_of_pos_right lead (Nat.pow_pos hp)
    _ = (b^5)^n * (2^(10^11*S)*(c^5)^n)^m := by
      rw [Nat.mul_assoc,Nat.mul_pow (2^(10^11*S))]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt gain) _)

#print axioms C7.Budget.scale
#print axioms C7.Budget.cleared
#print axioms C7.Budget.recurrence

#print axioms C7.Budget.exponent
#print axioms C7.Budget.surplus
end C7.Budget
