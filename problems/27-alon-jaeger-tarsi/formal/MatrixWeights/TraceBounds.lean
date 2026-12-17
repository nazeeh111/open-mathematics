import MatrixWeights.Root

/-!
# Integer signs and enclosures for the trace recursion
-/
namespace AJT.Weights

def numerators (a q : ℤ) : ℕ → ℤ × ℤ
  | 0 => (2,a)
  | n+1 => let c := numerators a q n
           (c.2, a*c.2-q*q*c.1)

def num (a q : ℤ) (j : ℕ) := (numerators a q j).1
theorem num_step (a q : ℤ) (j : ℕ) :
    num a q (j+2) = a * num a q (j+1) - q*q*num a q j := rfl

theorem scaled_num (a q : ℤ) (z : ℝ) (e : (q : ℝ) * z = a) (j : ℕ) :
    (num a q j : ℝ) = (q : ℝ)^j * C z j := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [num,numerators]
  | one => simpa only [num,numerators,pow_one,C_one] using e.symm
  | more n h k =>
    rw [num_step,Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_mul, h, k, ← e,
      step, pow_succ, pow_succ]
    ring

theorem root_of_integer_signs (a q : ℤ) (h : ℕ) (hq : 0 < q)
    (ha : q*num a q h < num a q (h+1))
    (hb : num (a+1) q (h+1) < q*num (a+1) q h) :
    ∃ z, (a : ℝ) ≤ q*z ∧ q*z ≤ (a : ℝ)+1 ∧ C z (h+1) = C z h := by
  have hp : (0 : ℝ) < q := Int.cast_pos.mpr hq
  let x := (a : ℝ)/q
  let y := ((a+1 : ℤ) : ℝ)/q
  have ex : (q : ℝ)*x = a := mul_div_cancel₀ _ hp.ne'
  have ey : (q : ℝ)*y = ((a+1 : ℤ) : ℝ) := mul_div_cancel₀ _ hp.ne'
  have xy : x ≤ y := by
    apply (mul_le_mul_left hp).mp
    rw [ex,ey,Int.cast_add,Int.cast_one]
    exact le_add_of_nonneg_right zero_le_one
  have ax : C x h < C x (h+1) := by
    have t := (Int.cast_lt (R := ℝ)).mpr ha
    rw [Int.cast_mul,scaled_num a q x ex,scaled_num a q x ex,pow_succ,
      ← mul_assoc, mul_comm (q : ℝ)] at t
    exact (mul_lt_mul_left (mul_pos (pow_pos hp h) hp)).mp t
  have by' : C y (h+1) < C y h := by
    have t := (Int.cast_lt (R := ℝ)).mpr hb
    rw [Int.cast_mul,scaled_num (a+1) q y ey,scaled_num (a+1) q y ey,pow_succ,
      ← mul_assoc (q : ℝ),mul_comm (q : ℝ)] at t
    exact (mul_lt_mul_left (mul_pos (pow_pos hp h) hp)).mp t
  obtain ⟨z,l,u,r⟩ := root xy h ax by'
  have b := mul_le_mul_of_nonneg_left l hp.le
  have c := mul_le_mul_of_nonneg_left u hp.le
  rw [ex] at b
  rw [ey,Int.cast_add,Int.cast_one] at c
  exact ⟨z,b,c,r⟩

/-- A local integer test for an approximate table of the scaled traces.
The upper bound e has the same units as the approximation c. -/
def stepBound (a q : ℤ) (c e : ℕ → ℤ) (n : ℕ) : Prop :=
  q*(2 * e (n+1) + e n) + |c (n+1)| + |a*c (n+1)-q*(c (n+2)+c n)| ≤ q*e (n+2)

instance (a q : ℤ) (c e : ℕ → ℤ) (n : ℕ) : Decidable (stepBound a q c e n) := by
  unfold stepBound
  infer_instance

theorem trace_enclosure (a q : ℤ) (h : ℕ) (hq : 0 < q) (ha : 0 ≤ a)
    (au : a+1 < 2*q) (z : ℝ) (l : (a : ℝ) ≤ q*z) (u : (q : ℝ)*z ≤ (a : ℝ)+1)
    (c e : ℕ → ℤ) (c0 : c 0 = 2*q) (c1 : c 1 = a)
    (e0 : e 0 = 0) (e1 : e 1 = 1)
    (chk : ∀ n, n+2 ≤ h → stepBound a q c e n) :
    ∀ n, n ≤ h → |(q : ℝ) * C z n - c n| ≤ e n := by
  have hp : (0 : ℝ) < q := Int.cast_pos.mpr hq
  have al : (0 : ℝ) ≤ a := Int.cast_nonneg.mpr ha
  have aq : (a : ℝ)+1 < 2*q := by exact_mod_cast au
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro _
    rw [C_zero,c0,e0,Int.cast_mul,Int.cast_zero,Int.cast_ofNat,mul_comm,sub_self,abs_zero]
  | one =>
    intro _
    rw [C_one,c1,e1,Int.cast_one,abs_le]
    constructor <;> linarith
  | more n h0 h1 =>
    intro hn
    specialize h0 (by omega)
    specialize h1 (by omega)
    have x : |(q : ℝ) * z| ≤ 2*(q : ℝ) := by
      rw [abs_of_nonneg (al.trans l)]
      exact u.trans aq.le
    have y : |(q : ℝ) * z - a| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have t := (Int.cast_le (R := ℝ)).mpr (chk n hn)
    push_cast at t
    let v := (q : ℝ)*z*((q : ℝ)*C z (n+1)-c (n+1))
    let w := (q : ℝ)*((q : ℝ)*C z n-c n)
    let i := ((q : ℝ)*z - a)*c (n+1)
    let j := (a : ℝ)*c (n+1) - q*((c (n+2) : ℝ)+c n)
    have hv : |v| ≤ 2*(q : ℝ)*e (n+1) := by
      unfold v
      rw [abs_mul]
      exact mul_le_mul x h1 (abs_nonneg _) ((abs_nonneg _).trans x)
    have hw : |w| ≤ (q : ℝ)*e n := by
      unfold w
      rw [abs_mul,abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left h0 hp.le
    have hi : |i| ≤ |(c (n+1) : ℝ)| := by
      unfold i
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right y (abs_nonneg _)).trans (le_of_eq (one_mul _))
    have eq : (q : ℝ)*((q : ℝ)*C z (n+2)-c (n+2)) = v-w+i+j := by
      unfold v w i j
      rw [step]
      ring
    apply (mul_le_mul_left hp).mp
    have hm (t : ℝ) : (q : ℝ)*|t| = |(q : ℝ)*t| := by rw [abs_mul,abs_of_pos hp]
    rw [hm,eq]
    refine (abs_add_le _ _).trans ?_
    have tb := (abs_add_le (v-w) i).trans (add_le_add
      ((abs_sub v w).trans (add_le_add hv hw)) hi)
    apply (add_le_add tb le_rfl).trans
    unfold j
    rw [show 2*(q : ℝ)*e (n+1) + q*(e n : ℝ) = q*(2*(e (n+1) : ℝ) + e n) by ring]
    exact t

end AJT.Weights
