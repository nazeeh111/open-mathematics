import Prophet58.QuartMass
import Prophet58.QuartTest
import Prophet58.BandMeasure

/-! Integers in units of the horizon times the Beta(4,m+1) law. -/
namespace Prophet58.Quart
noncomputable section
open Band (base Tile real real_add base_pos toll)

def amount (m a : ℕ) : ℝ := (a:ℝ)/massBase m

theorem denominator (m : ℕ) : 0 < (massBase m:ℝ) := by
  have := base_pos
  rw [massBase,Nat.cast_mul,Nat.cast_pow]
  positivity

theorem real_thrice (d : ℕ) : real (3*d) = 3*real d := by
  simp only [real,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]

theorem amount_zero (m : ℕ) : amount m 0 = 0 := by simp [amount]
theorem amount_add (m a b : ℕ) : amount m (a+b) = amount m a + amount m b := by
  simp [amount,add_div]
theorem amount_sub (m : ℕ) {a b : ℕ} (h : b ≤ a) :
    amount m (a-b) = amount m a - amount m b := by
  simp only [amount,Nat.cast_sub h,sub_div]
theorem amount_twice (m b : ℕ) : amount m (2*b) = 2*amount m b := by
  rw [two_mul,amount_add,two_mul]
theorem amount_thrice (m b : ℕ) : amount m (3*b) = 3*amount m b := by
  simp only [amount,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]

theorem real_four (d : ℕ) : real (4*d) = 4*real d := by
  simp only [real,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]

theorem amount_four (m b : ℕ) : amount m (4*b) = 4*amount m b := by
  simp only [amount,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]

theorem amount_root (m h : ℕ) : amount m (6*h*base^(m+4)) = real h := by
  rw [amount,real,massBase]
  push_cast
  rw [pow_succ _ (m+4)]
  have u := base_pos
  rw [div_eq_div_iff (by positivity) u.ne']
  ring

theorem mass_formula (m : ℕ) {p : ℕ} (h : p ≤ base) :
    mass m (real p) = amount m (massAt m p) := by
  rw [mass,real,amount,massAt,massBase,bracket]
  push_cast [Nat.cast_sub h]
  rw [show 1-(p:ℝ)/base=(base-p:ℝ)/base by have := base_pos;field_simp]
  rw [div_pow,show m+5=m+1+4 by omega,pow_add (base:ℝ) (m+1) 4]
  have := base_pos
  field_simp
  ring

theorem take_formula (m : ℕ) {p : ℕ} (h : p ≤ base) :
    moment m (real p) = amount m (takeAt m p) := by
  rw [moment,real,amount,takeAt,massBase,bracket]
  push_cast [Nat.cast_sub h]
  rw [show 1-(p:ℝ)/base=(base-p:ℝ)/base by have := base_pos;field_simp]
  rw [div_pow,show m+5=m+1+4 by omega,pow_add (base:ℝ) (m+1) 4]
  have := base_pos
  field_simp
  ring

def partialArea (m : ℕ) (v : Tile) (f : ℝ → ℝ) :=
  area m (real v.lo) (real v.hi) f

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
  · rw [partialArea,area_mass,mass_formula _ (a.trans b),mass_formula _ b,
      W,weight,amount_sub _ d]
  · rw [partialArea,area_moment,take_formula _ (a.trans b),take_formula _ b,
      X,accept,amount_sub _ e]
  · rw [Y,reject,amount_sub _ f]
    rfl
  · rw [W,amount,div_le_div_iff₀ (denominator m) (by norm_num),mul_comm _ 4]
    exact_mod_cast g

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
end Prophet58.Quart
