import KernelWidth
import KernelBound

/-! Explicit bounds for the two possible search ranges. The long-board
test handles both walls of at least three periods. For shorter heights
the parallel schedule costs at most 80b+16 periods per connection. -/
namespace PalletLoading.Waste
open Lines Relay

variable {a b W H K n : ℕ}

theorem fast (ha : 0<a) (hb : 0<b) (short : H<3*(a*b)) :
    Parallel.duration a b H≤80*b+16 := by
  have x : H/a<3*b := (Nat.div_lt_iff_lt_mul ha).mpr
    (by rw [show 3*b*a=3*(a*b) by ring]; exact short)
  have y : H/(a*b)<3 := (Nat.div_lt_iff_lt_mul (Nat.mul_pos ha hb)).mpr short
  have z := Nat.mul_le_mul_right (4*(H/a+b)+4) (show H/(a*b)≤2 by omega)
  unfold Parallel.duration Parallel.time Parallel.delay
  omega

private theorem areaBound (hk : 0<K) (hb : b≤6*K) (ab : a≤b)
    (ha : 0<a) (short : H<3*(a*b)) : retained a b H K+1≤30*(6*K)^2 := by
  have speed := fast ha (ha.trans_le ab) short
  have limit : Parallel.duration a b H+6≤502*K := by omega
  have estimate := Nat.mul_le_mul (show K+1≤2*K by omega) limit
  have prod : 2*K*(502*K)=1004*K^2 := by ring
  have pos : 0<K^2 := Nat.pow_pos hk
  rw [prod] at estimate
  unfold retained
  rw [show 30*(6*K)^2=1080*K^2 by ring]
  omega

theorem short_bounds (hk : 0<K) (ha : 0<a) (ab : a≤b) (hb : b≤6*K)
    (short : H<3*(a*b)) :
    reducedWidth W H a b K≤30*(6*K)^4 ∧ H≤3*(6*K)^2 := by
  have area : a*b≤(6*K)^2 := by rw [pow_two]; exact Nat.mul_le_mul (ab.trans hb) hb
  have x := areaBound hk hb ab ha short
  refine ⟨?_,by omega⟩
  exact (width_lt ha (ha.trans_le ab) W H K).le.trans
    ((Nat.mul_le_mul x area).trans (le_of_eq (by ring)))

theorem short_count (hk : 0<K) (ha : 0<a) (ab : a≤b) (hb : b≤6*K)
    (short : H<3*(a*b))
    (area : reducedWidth W H a b K*H=n*(a*b)+K) :
    reducedWidth W H a b K≤budget K ∧ H≤budget K ∧ n≤budget K := by
  let R := reducedWidth W H a b K
  have small := short_bounds (W:=W) hk ha ab hb short
  have tall : H≤3*(6*K)^4 := small.2.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (show 0<6*K by omega) (by decide)))
  have count : n≤3*R := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos ha (ha.trans_le ab))
    calc
      _ ≤ R*H := by unfold R; omega
      _ ≤ R*(3*(a*b)) := Nat.mul_le_mul_left _ short.le
      _ = _ := by ring
  unfold budget
  unfold R at count
  omega

theorem dense_count (ha : 0<a) (ab : a≤b) (hb : b≤6*K)
    (tall : 3*(a*b)≤H) (order : H≤W) (small : ¬(Board.mk W H a b n).Long)
    (area : W*H=n*(a*b)+K) :
    W≤budget K ∧ H≤budget K ∧ n≤budget K := by
  have pos := Nat.mul_pos ha (ha.trans_le ab)
  have upper : W<30*a*(a*b) := by
    by_contra bad
    apply small
    exact ⟨(Nat.le_div_iff_mul_le pos).mpr (tall.trans order),
      (Nat.le_div_iff_mul_le pos).mpr tall,Or.inl ((Nat.le_div_iff_mul_le pos).mpr (le_of_not_gt bad))⟩
  have U : a≤6*K := ab.trans hb
  have p : a*b≤(6*K)^2 := by rw [pow_two]; exact Nat.mul_le_mul U hb
  have base : W≤30*(6*K)^3 :=
    upper.le.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ U) p).trans (le_of_eq (by ring)))
  have width : W≤budget K := base.trans
    (Nat.mul_le_mul (by decide : 30≤900)
      (Nat.pow_le_pow_right (show 0<6*K by omega) (by decide : 3≤4)))
  refine ⟨width,order.trans width,?_⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ W*H := by omega
    _ ≤ 30*a*(a*b)*(30*a*(a*b)) := Nat.mul_le_mul upper.le (order.trans upper.le)
    _ = 900*(a*a)*(a*b)*(a*b) := by ring
    _ ≤ 900*((6*K)^2)*((6*K)^2)*(a*b) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (by rw [pow_two]; exact Nat.mul_le_mul U U)) p)
    _ = _ := by unfold budget; ring

#print axioms fast
#print axioms short_bounds
#print axioms short_count
#print axioms dense_count
end PalletLoading.Waste
