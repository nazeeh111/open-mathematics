import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Carry-free tests of linear inequalities in a row of integers.
The radix and the high bit of each digit are fixed. -/
namespace Prophet58.Channel

def radix : ℕ := 2^256
def flag : ℕ := 2^255
def atPos (x i : ℕ) : ℕ := x / radix^i
def digit (x i : ℕ) : ℕ := atPos x i % radix

theorem radix_pos : 0 < radix := by decide
theorem radix_eq : radix = flag + flag := by decide

variable {x y a b i n : ℕ}

theorem pos_zero (x : ℕ) : atPos x 0 = x := by simp [atPos]

theorem pos_step (x i : ℕ) : atPos x (i+1) = atPos x i / radix := by
  rw [atPos,atPos,pow_succ,Nat.div_div_eq_div_mul]

theorem reconstruct (x i : ℕ) :
    atPos x i = digit x i + radix * atPos x (i+1) := by
  rw [digit,pos_step,Nat.mod_add_div]

theorem divide (h : x < radix) (y : ℕ) :
    (x + radix*y)/radix = y := by
  rw [Nat.add_mul_div_left _ _ radix_pos,Nat.div_eq_of_lt h,zero_add]

theorem digit_lt (x i : ℕ) : digit x i < radix := Nat.mod_lt _ radix_pos

theorem digit_shift (x d i : ℕ) :
    digit (x >>> (256*d)) i = digit x (i+d) := by
  unfold digit atPos
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,add_comm i d,pow_add]
  simp only [radix,pow_mul]

theorem pos_add (h : ∀ i < n, digit x i + digit y i < radix) :
    atPos (x+y) n = atPos x n + atPos y n := by
  induction n with
  | zero => simp only [pos_zero]
  | succ i ih =>
    rw [pos_step,ih (fun j hj => h j (by omega)),reconstruct x i,reconstruct y i]
    rw [show digit x i + radix*atPos x (i+1) + (digit y i + radix*atPos y (i+1)) =
        digit x i + digit y i + radix*(atPos x (i+1)+atPos y (i+1)) by ring]
    exact divide (h i (by omega)) _

theorem add_digit (h : ∀ i < n, digit x i + digit y i < radix) (hi : i < n) :
    digit (x+y) i = digit x i + digit y i := by
  rw [digit,pos_add (fun j hj => h j (lt_trans hj hi)),reconstruct x i,reconstruct y i]
  rw [show digit x i + radix*atPos x (i+1) + (digit y i + radix*atPos y (i+1)) =
      digit x i + digit y i + radix*(atPos x (i+1)+atPos y (i+1)) by ring]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h i hi)]

theorem pos_scale (h : ∀ i < n, a*digit x i < radix) :
    atPos (a*x) n = a*atPos x n := by
  induction n with
  | zero => simp only [pos_zero]
  | succ i ih =>
    rw [pos_step,ih (fun j hj => h j (by omega)),reconstruct x i,
      show a*(digit x i + radix*atPos x (i+1)) =
        a*digit x i + radix*(a*atPos x (i+1)) by ring]
    exact divide (h i (by omega)) _

theorem scale_digit (h : ∀ i < n, a*digit x i < radix) (hi : i < n) :
    digit (a*x) i = a*digit x i := by
  rw [digit,pos_scale (fun j hj => h j (lt_trans hj hi)),reconstruct x i,
    show a*(digit x i + radix*atPos x (i+1)) =
      a*digit x i + radix*(a*atPos x (i+1)) by ring]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h i hi)]

theorem pos_sub (h : ∀ i < n, digit y i ≤ digit x i) :
    atPos (x-y) n = atPos x n - atPos y n := by
  induction n with
  | zero => simp only [pos_zero]
  | succ i ih =>
    rw [pos_step,ih (fun j hj => h j (by omega))]
    rcases le_total (atPos y (i+1)) (atPos x (i+1)) with u|u
    · have f := h i (by omega)
      have e : atPos x i - atPos y i =
          digit x i - digit y i + radix*(atPos x (i+1)-atPos y (i+1)) := by
        rw [reconstruct x i,reconstruct y i,Nat.mul_sub]
        have v := Nat.mul_le_mul_left radix u
        omega
      rw [e,divide (lt_of_le_of_lt (Nat.sub_le _ _) (digit_lt _ _))]
    · rw [Nat.sub_eq_zero_of_le u]
      apply Nat.div_eq_of_lt
      have v := Nat.mul_le_mul_left radix u
      rw [reconstruct x i,reconstruct y i]
      have d := digit_lt x i
      omega

theorem sub_digit (h : ∀ i < n, digit y i ≤ digit x i) (hy : y ≤ x) (hi : i < n) :
    digit (x-y) i = digit x i - digit y i := by
  have f := h i hi
  have u : atPos y (i+1) ≤ atPos x (i+1) := Nat.div_le_div_right hy
  rw [digit, pos_sub (fun j hj => h j (lt_trans hj hi))]
  have e : atPos x i - atPos y i =
      digit x i - digit y i + radix*(atPos x (i+1)-atPos y (i+1)) := by
    rw [reconstruct x i,reconstruct y i,Nat.mul_sub]
    have v := Nat.mul_le_mul_left radix u
    omega
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt
    (lt_of_le_of_lt (Nat.sub_le _ _) (digit_lt x i))]

end Prophet58.Channel
