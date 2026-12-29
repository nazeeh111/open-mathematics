import KernelRaw

/-! Explicit binary bounds for the five output fields and for the
certificate. For a polynomial waste bound in input digits, the latter
becomes polynomial in the input digits. -/

namespace PalletLoading.Waste

variable {A B u v n k : ℕ}

def digits (x : ℕ) := x.log2+1
def inputBits (A B u v n : ℕ) := digits A+digits B+digits u+digits v+digits n
def fieldBits (k : ℕ) := 21+4*digits k

private theorem polynomial (k : ℕ) : budget k=1166400*k^4 := by unfold budget; ring

private theorem short (h : 0<k) : budget k<2^(fieldBits k) := by
  have size : k<2^(digits k) := (Nat.log2_lt h.ne').mp (Nat.lt_succ_self _)
  calc
    _ = 1166400*k^4 := polynomial k
    _ < 2^21*k^4 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos h)
    _ ≤ 2^21*(2^(digits k))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size.le _)
    _ = 2^(fieldBits k) := by rw [← pow_mul,mul_comm (digits k),← pow_add]; rfl

def Board.FitsBits (Q : Board) (d : ℕ) :=
  Q.W<2^d ∧ Q.H<2^d ∧ Q.a<2^d ∧ Q.b<2^d ∧ Q.n<2^d

/-- Every output field fits in 21 plus four times the number of
digits of max(1,K), including arithmetic and zero-waste cases. -/
theorem kernel_bits (hu : 0<u) (hv : 0<v) (hn : 0<n) :
    (kernel A B u v n).board.FitsBits (fieldBits (parameter A B u v n)) := by
  let k := parameter A B u v n
  have pos : 0<k := (show 0<1 by decide).trans_le (le_max_left _ _)
  have h := kernel_spec (A:=A) (B:=B) hu hv hn
  have bound := short pos
  have small : 6*k≤budget k := by
    rw [polynomial]
    have f : k^1≤k^4 := Nat.pow_le_pow_right pos (by decide)
    rw [pow_one] at f
    omega
  obtain ⟨_,_,_,ab,_,x,y,t,size,_⟩ := h
  exact ⟨x.trans_lt bound,y.trans_lt bound,((ab.trans size).trans small).trans_lt bound,
    (size.trans small).trans_lt bound,t.trans_lt bound⟩

private theorem code_limit (h : 0<k) : 2*(900*(6*k)^4+k)≤2332802*k^4 := by
  have f : k^1≤k^4 := Nat.pow_le_pow_right h (by decide)
  rw [pow_one] at f
  change 2*(budget k+k)≤_
  rw [polynomial]
  omega

/-- Here C and d are any fixed polynomial-bound constants. This
theorem bounds certificate length. The bit-operation cost of the
entire Lean implementation is outside its scope. -/
theorem polynomial_waste (hu : 0<u) (hv : 0<v) (hn : 0<n) (C d : ℕ)
    (bound : parameter A B u v n ≤ C*(inputBits A B u v n)^d) :
    RealPacks A B u v n ↔ ∃ code : List Bool,
      code.length ≤ 2332802*C^4*(inputBits A B u v n)^(d*4) ∧
      verify A B u v n code=true := by
  constructor
  · intro fit
    obtain ⟨code,len,yes⟩ := (verify_iff hu hv hn).mp fit
    have pos : 0<parameter A B u v n := (show 0<1 by decide).trans_le (le_max_left _ _)
    refine ⟨code,?_,yes⟩
    calc
      _ ≤ 2332802*(parameter A B u v n)^4 := len.trans (code_limit pos)
      _ ≤ 2332802*(C*(inputBits A B u v n)^d)^4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
      _ = _ := by rw [mul_pow,← mul_assoc,← pow_mul]
  · exact fun ⟨_,_,yes⟩ => verify_sound hu hv hn yes

#print axioms kernel_bits
#print axioms polynomial_waste
end PalletLoading.Waste
