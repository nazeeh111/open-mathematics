import Direct.FairScale

/-!
Select one rule at each dimension and budget. Neither the desired
advantage nor the exponent to be defeated enters this selection.
Integer bounds give the rate at the midpoint without real logarithms.
-/
open UniformBarrier Direct.UniformCost Direct.UniformCost.Width Direct.Read
noncomputable section
namespace Direct.RowPair

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8000

def copies (j : ℕ) := (5^(j+1)-1)/4^(j+1)+1
def bits (j : ℕ) := width j (copies j)
def threshold (j : ℕ) := 2^(5*bits j)
def allowed (N q j : ℕ) : Prop :=
  threshold j ≤ N ∧
  2*count j (copies j)*N ≤ 4*count j (copies j)*q+N

instance (N q : ℕ) : DecidablePred (allowed N q) :=
  fun j => by unfold allowed; infer_instance

def top (N q : ℕ) := Nat.findGreatest (allowed N q) N
def times (N j : ℕ) := N.log2 / (5*bits j)

theorem copies_pos (j : ℕ) : 0 < copies j := Nat.succ_pos _

theorem bounds (j : ℕ) : 5^(j+1) ≤ bits j ∧ bits j ≤ 2*5^(j+1) := by
  have p : 0 < 4^(j+1) := pow_pos (by decide) _
  have h := Nat.div_add_mod (5^(j+1)-1) (4^(j+1))
  have m := Nat.mod_lt (5^(j+1)-1) p
  have u := Nat.pow_le_pow_left (show 4 ≤ 5 by decide) (j+1)
  unfold bits width copies
  rw [add_mul,one_mul,mul_comm (_/_)]
  omega

theorem bits_pos (j : ℕ) : 0 < bits j :=
  lt_of_lt_of_le (pow_pos (by decide) _) (bounds j).1

theorem order (j : ℕ) : j < threshold j := by
  have a := Nat.pow_le_pow_left (show 2 ≤ 5 by decide) (j+1)
  have b := Nat.lt_two_pow_self (n := j+1)
  have t := Nat.lt_two_pow_self (n := 5*bits j)
  unfold threshold
  have h := (bounds j).1
  omega

theorem choose_top {N q j : ℕ} (h : allowed N q j) :
    j ≤ top N q ∧ allowed N q (top N q) := by
  have b := le_trans (order j).le h.1
  exact ⟨Nat.le_findGreatest b h,Nat.findGreatest_spec b h⟩

theorem runs {N j : ℕ} (h : threshold j ≤ N) :
    0 < times N j ∧ 2^(5*times N j*bits j) ≤ N ∧
      N < 2^(10*times N j*bits j) := by
  have p : 0 < 5*bits j := Nat.mul_pos (by decide) (bits_pos j)
  have n : N ≠ 0 := (lt_of_le_of_lt (Nat.zero_le j) (lt_of_lt_of_le (order j) h)).ne'
  have u : 5*bits j ≤ N.log2 := le_of_not_gt (fun z =>
    not_lt_of_ge h ((Nat.log2_lt n).mp z))
  have t : 0 < times N j := by
    unfold times
    exact Nat.div_pos u p
  refine ⟨t,?_,?_⟩
  · have z : 5*times N j*bits j ≤ N.log2 := by
      rw [show 5*times N j*bits j = (5*bits j)*times N j by ring]
      exact Nat.mul_div_le _ _
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) z).trans (Nat.log2_self_le n)
  apply (Nat.log2_lt n).mp
  have a : N.log2 < (times N j+1)*(5*bits j) :=
    (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  have b := Nat.mul_le_mul_right (5*bits j) (show times N j+1 ≤ 2*times N j by omega)
  linarith only [a,b]

theorem limit_size (j : ℕ) : 2 * count j (copies j) ≤ threshold j := by
  have h := bits_pos j
  change 2*2^bits j ≤ 2^(5*bits j)
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem half_ok {N j : ℕ} (n : threshold j ≤ N) : allowed N (N/2) j := by
  have h := Nat.mul_le_mul_left (2*count j (copies j)) (show N ≤ 2*(N/2)+1 by omega)
  exact ⟨n,by linarith only [h,n,limit_size j]⟩

theorem sharp_level {N : ℕ} (j : ℕ) (e : j = top N (N/2)) :
    N < 2^(50*5^(j+1)) := by
  have z : N < threshold (j+1) := by
    by_contra no
    have h := (choose_top (half_ok (le_of_not_gt no))).1
    omega
  refine lt_of_lt_of_le z (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)
  have h := (bounds (j+1)).2
  rw [pow_succ 5 (j+1)] at h
  linarith

theorem small_input {j N : ℕ} (h : threshold j ≤ N) :
    Fintype.card (Domain j (copies j) (times N j)) ≤ 1 + N.log2^2 := by
  let k := copies j
  let r := times N j
  have room : (5*bits j)*r ≤ N.log2 := Nat.mul_div_le _ _
  have positive' : 0 < r := (runs h).1
  have c := Nat.pow_le_pow_left (show 3 ≤ 5 by decide) (j+1)
  have l : 3^(j+1) ≤ bits j := c.trans (bounds j).1
  have u : bits j ≤ r*bits j := by simpa using Nat.mul_le_mul_right _ positive'
  have x : r*bits j ≤ N.log2 := by linarith only [room,Nat.zero_le (bits j*r)]
  rw [dimensions]
  have y := Nat.mul_le_mul x ((l.trans u).trans x)
  have e : 12^(j+1) = 4^(j+1)*3^(j+1) := by rw [← mul_pow]; rfl
  change 1 + k*r*12^(j+1) ≤ _
  change r*(k*4^(j+1))*3^(j+1) ≤ _ at y
  rw [e]
  linarith only [y]

end Direct.RowPair
