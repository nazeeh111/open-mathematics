import Prophet58.PairMass
import Prophet58.BandTest

/-! Interpret the integers as integrals against (m+3) Beta(2,m+1).
The normalizer for mass differs from that used for endpoints. -/
namespace Prophet58.Band
noncomputable section
open Set

def real (a : ℕ) : ℝ := (a:ℝ)/base
def amount (m a : ℕ) : ℝ := (a:ℝ)/massBase m

theorem base_pos : 0 < (base:ℝ) := by norm_num [base]

theorem denominator (m : ℕ) : 0 < (massBase m:ℝ) := by
  rw [massBase,Nat.cast_pow]
  exact pow_pos base_pos _

theorem real_nonneg (x : ℕ) : 0 ≤ real x := div_nonneg (Nat.cast_nonneg _) base_pos.le
theorem real_mono : Monotone real :=
  fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) base_pos.le
theorem real_le_one {x : ℕ} (h : x ≤ base) : real x ≤ 1 :=
  (div_le_one base_pos).mpr (Nat.cast_le.mpr h)
theorem real_zero : real 0 = 0 := by simp [real]
theorem real_base : real base = 1 := div_self base_pos.ne'

theorem real_add (a b : ℕ) : real (a+b) = real a+real b := by
  rw [real,real,real,Nat.cast_add,add_div]

theorem real_twice (d : ℕ) : real (2*d) = 2*real d := by rw [two_mul,real_add,two_mul]

theorem amount_zero (m : ℕ) : amount m 0 = 0 := by simp [amount]
theorem amount_add (m a b : ℕ) : amount m (a+b) = amount m a + amount m b := by
  simp [amount,add_div]
theorem amount_sub (m : ℕ) {a b : ℕ} (h : b ≤ a) :
    amount m (a-b) = amount m a - amount m b := by
  simp only [amount,Nat.cast_sub h,sub_div]
theorem amount_twice (m b : ℕ) : amount m (2*b) = 2*amount m b := by
  rw [two_mul,amount_add,two_mul]
theorem amount_root (m h : ℕ) : amount m (h*base^(m+2)) = real h := by
  rw [amount,real,massBase,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,pow_succ _ (m+2)]
  have u := base_pos
  rw [div_eq_div_iff (by positivity) u.ne']
  ring

theorem mass_formula (m : ℕ) {p : ℕ} (h : p ≤ base) :
    Pair.mass m (real p) = amount m (massAt m p) := by
  rw [Pair.mass,real,amount,massAt,massBase,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h]
  push_cast
  rw [show 1-(p:ℝ)/base=(base-p:ℝ)/base by have := base_pos;field_simp]
  rw [div_pow,show m+3=m+1+2 by omega,pow_add (base:ℝ) (m+1) 2]
  have := base_pos
  field_simp
  ring

theorem take_formula (m : ℕ) {p : ℕ} (h : p ≤ base) :
    Pair.moment m (real p) = amount m (takeAt m p) := by
  rw [Pair.moment,real,amount,takeAt,massBase,Nat.cast_mul]
  push_cast [Nat.cast_sub h]
  rw [show 1-(p:ℝ)/base=(base-p:ℝ)/base by have := base_pos;field_simp]
  rw [div_pow,show m+3=m+1+2 by omega,pow_add (base:ℝ) (m+1) 2]
  have := base_pos
  field_simp
  ring

def partialArea (m : ℕ) (v : Tile) (f : ℝ → ℝ) :=
  Pair.area m (real v.lo) (real v.hi) f

def W (m : ℕ) (v : Tile) := amount m (weight m v)
def X (m : ℕ) (v : Tile) := amount m (accept m v)
def Y (m : ℕ) (v : Tile) := amount m (reject m v)

structure Regular (m : ℕ) (v : Tile) : Prop where
  lo : v.lo ≤ v.hi
  hi : v.hi ≤ base
  bound : v.top ≤ base
  mass : partialArea m v (fun _ => 1) = W m v
  moment : partialArea m v id = X m v
  rest : Y m v = W m v-X m v
  size : W m v ≤ 5/4

theorem valid {m : ℕ} {v : Tile} (h : regular m v = true) : Regular m v := by
  simp only [regular,decide_eq_true_eq] at h
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  refine ⟨a,b,c,?_,?_,?_,?_⟩
  · rw [partialArea,Pair.area_mass,mass_formula _ (a.trans b),mass_formula _ b,
      W,weight,amount_sub _ d]
  · rw [partialArea,Pair.area_moment,take_formula _ (a.trans b),take_formula _ b,
      X,accept,amount_sub _ e]
  · rw [Y,reject,amount_sub _ f]
    rfl
  · rw [W,amount,div_le_div_iff₀ (denominator m) (by norm_num),mul_comm _ 4]
    exact_mod_cast g

def toll : ℝ := 1/10^10
def epsilon : ℝ := 3/10^12

theorem difference {m a b : ℕ} (h : near m a b = true) :
    |amount m a - amount m b| ≤ toll := by
  simp only [near,decide_eq_true_eq] at h
  have p := (Nat.cast_le (α := ℝ)).mpr h.1
  have q := (Nat.cast_le (α := ℝ)).mpr h.2
  push_cast at p q
  rw [amount,amount,toll,← sub_div,abs_div,abs_of_pos (denominator m),
    div_le_div_iff₀ (denominator m) (by norm_num),← abs_of_pos (show (0:ℝ) < 10^10 by norm_num),
    ← abs_mul,abs_le]
  constructor <;> linarith only [p,q]

end
end Prophet58.Band
