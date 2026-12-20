import Prophet58.ChannelDigits

/-! Every high bit in a comparison is tested by a single conjunction.
There are no assumptions on the integers read from the certificate. -/
namespace Prophet58.Channel

def ones (n : ℕ) := (radix^n-1)/(radix-1)
def copies (x n : ℕ) := x * ones n
def guards (n : ℕ) := copies flag n

variable {x y a b i n : ℕ}

theorem ones_identity (n : ℕ) :
    radix^n = 1 + (radix-1)*ones n := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    have a : 1 ≤ radix := by decide
    have b : 0 < radix-1 := by decide
    have e : radix^(n+1)-1 = (radix-1)*(1+radix*ones n) := by
      rw [pow_succ, ih, mul_add (radix-1) 1 _, mul_one,
        show (radix-1)*(radix*ones n) = (radix-1)*ones n*radix by ring,
        add_mul,one_mul]
      omega
    have h : ones (n+1) = 1+radix*ones n := Nat.div_eq_of_eq_mul_right b e
    rw [h, ← e]
    have d := Nat.pow_pos (n:=n+1) radix_pos
    omega

theorem ones_succ (n : ℕ) : ones (n+1) = 1+radix*ones n := by
  have h : 0 < radix-1 := by decide
  apply Nat.eq_of_mul_eq_mul_left h
  have u := ones_identity (n+1)
  rw [pow_succ,ones_identity n,add_mul,one_mul] at u
  rw [mul_add,mul_one,
    show (radix-1)*(radix*ones n) = (radix-1)*ones n*radix by ring]
  have a : 1 ≤ radix := by decide
  omega

theorem copies_succ (x n : ℕ) :
    copies x (n+1) = x+radix*copies x n := by
  unfold copies
  rw [ones_succ]
  ring

theorem copies_digit (h : x < radix) (hi : i < n) :
    digit (copies x n) i = x := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rw [digit,pos_zero,copies_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [copies_succ,digit,atPos,pow_succ',← Nat.div_div_eq_div_mul,divide h]
      exact ih (by omega)

theorem guards_digit (hi : i < n) : digit (guards n) i = flag :=
  copies_digit (by decide) hi

theorem bits_eq (x i : ℕ) :
    atPos x i = x >>> (256*i) := by
  rw [Nat.shiftRight_eq_div_pow,pow_mul];rfl

theorem and_digit (x y i : ℕ) :
    digit (x &&& y) i = digit x i &&& digit y i := by
  simp only [digit,bits_eq,Nat.shiftRight_and_distrib,radix,Nat.and_mod_two_pow]

theorem cut_digit (x : ℕ) (hi : i < n) :
    digit (x % radix^n) i = digit x i := by
  have t : radix^i * radix ∣ radix^n := by
    rw [←pow_succ]
    exact pow_dvd_pow _ hi
  unfold digit atPos
  rw [←Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ t,
    Nat.mod_mul_right_div_self]

theorem power_digit (hi : i < n) :
    digit (radix^n) i = 0 := by
  rw [←cut_digit _ hi, Nat.mod_self]
  simp [digit,atPos]

theorem checked_bit {z : ℕ} (hz : z &&& flag = flag) : flag ≤ z := by
  rw [←hz]
  exact Nat.and_le_left

/-- The difference has a high bit in every position if and only if
there is no negative entry. We need the forward implication. -/
def test (n x y : ℕ) : Bool :=
  let g := guards n
  decide (((radix^n+g+y - (x % radix^n)) &&& g) = g)

theorem test_sound (h : test n x y = true)
    (u : ∀ i < n, digit x i < flag)
    (v : ∀ i < n, digit y i < flag) (hi : i < n) :
    digit x i ≤ digit y i := by
  have e : ∀ i < n, digit (radix^n + guards n) i = flag := by
    intro k hk
    rw [add_digit (n:=n) _ hk,power_digit hk,guards_digit hk,zero_add]
    intro j hj
    rw [power_digit hj,guards_digit hj,zero_add]
    decide
  have f : ∀ i < n, digit (radix^n+guards n+y) i = flag+digit y i := by
    intro k hk
    rw [add_digit (n:=n) _ hk,e _ hk]
    intro j hj
    rw [e _ hj,radix_eq]
    exact Nat.add_lt_add_left (v j hj) _
  have a : ∀ i < n, digit (x%radix^n) i ≤ digit (radix^n+guards n+y) i := by
    intro j hj
    rw [cut_digit _ hj,f _ hj]
    exact le_trans (u j hj).le (Nat.le_add_right _ _)
  have b : x%radix^n ≤ radix^n+guards n+y :=
    le_trans (Nat.mod_lt x (pow_pos radix_pos n)).le
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  unfold test at h
  have h' := congrArg (fun z => digit z i) (of_decide_eq_true h)
  dsimp only at h'
  rw [and_digit,guards_digit hi,sub_digit a b hi,cut_digit _ hi,f i hi] at h'
  have k := checked_bit h'
  have w := u i hi
  omega

end Prophet58.Channel
