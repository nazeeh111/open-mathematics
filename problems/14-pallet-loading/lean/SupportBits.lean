import SupportSize

/-! Convert the polynomial bound on magnitudes to a direct bound on
the number of binary digits in each of the ten certificate fields. -/

namespace PalletLoading.Support

variable {W H a b n : ℕ}

private theorem magnitude (D : ℕ) (hd : 0<D) :
    let B := 2*(D*D)+D
    let C := 2*(B*B)
    let S := C*(C+1)+1
    2*(B*S)*(B+1)+1 ≤ 8233*D^12 := by
  intro B C S
  have pow (i : ℕ) : 1≤D^i := Nat.pow_pos hd
  have b : B≤3*D^2 := by
    have e := Nat.le_mul_of_pos_left D hd
    unfold B
    rw [pow_two]
    omega
  have b' : B+1≤4*D^2 := by have := pow 2; omega
  have c : C≤18*D^4 := by
    have g := Nat.mul_le_mul_left 2 (Nat.mul_le_mul b b)
    exact g.trans (le_of_eq (by ring))
  have c' : C+1≤19*D^4 := by have := pow 4; omega
  have s : S≤343*D^8 := by
    have e : C*(C+1)≤342*D^8 := (Nat.mul_le_mul c c').trans (le_of_eq (by ring))
    have := pow 8
    unfold S
    omega
  have t : 2*(B*S)*(B+1) ≤ 8232*D^12 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul b s)) b').trans (le_of_eq (by ring))
  have := pow 12
  omega

private theorem polynomial (W H n : ℕ) : radius W H n ≤ 8233*(W+H+n+1)^24 := by
  let D := W*W+W+(H*H+H)+n+1
  let U := W+H+n+1
  have hd : 0<D := by unfold D; omega
  have small : D≤U^2 := by
    calc
      _ = W*W+H*H+1*U := by unfold D U; ring
      _ ≤ W*U+H*U+1*U := Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ (show W≤U by unfold U; omega))
        (Nat.mul_le_mul_left _ (show H≤U by unfold U; omega))) le_rfl
      _ = (W+H+1)*U := by ring
      _ ≤ U*U := Nat.mul_le_mul_right _ (by unfold U; omega)
      _ = U^2 := by ring
  calc
    _ ≤ 8233*D^12 := magnitude D hd
    _ ≤ 8233*(U^2)^12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)
    _ = _ := congrArg (8233*·) (pow_mul U 2 12).symm

def bits (W H n : ℕ) : ℕ := 14+24*((W+H+n+1).log2+1)

theorem radius_lt (W H n : ℕ) : radius W H n < 2^(bits W H n) := by
  let U := W+H+n+1
  have h : 0<U := by unfold U; omega
  have lim : U<2^(U.log2+1) := (Nat.log2_lt h.ne').mp (by omega)
  calc
    _ ≤ 8233*U^24 := polynomial W H n
    _ < 2^14*U^24 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos h)
    _ ≤ 2^14*(2^(U.log2+1))^24 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lim.le _)
    _ = 2^(bits W H n) := by
      rw [← pow_mul,Nat.mul_comm (U.log2+1) 24,← pow_add]
      rfl

def Probe.FitsBits (p : Probe) (d : ℕ) : Prop :=
  p.u<2^d ∧ p.v<2^d ∧ p.r<2^d ∧ p.s<2^d ∧ p.m<2^d

/-- Two probes, with five fields each, suffice to witness failure of
all orientation splits. Each field has at most bits W H n binary digits. -/
theorem bits_iff (ha : 0<a) (hb : 0<b) :
    (∃ p q : Probe, p.FitsBits (bits W H n) ∧ q.FitsBits (bits W H n) ∧
      verify W H a b n p q=true) ↔ ¬∃ k l, k+l=n ∧ Compatible W H a b k l := by
  constructor
  · rintro ⟨p,q,_,_,yes⟩
    exact (verify_iff ha hb).mp ⟨p,q,yes⟩
  · intro h
    obtain ⟨p,q,hp,hq,yes⟩ := (bounded_iff ha hb).mpr h
    have small (p : Probe) (s : p.Short (radius W H n)) : p.FitsBits (bits W H n) := by
      have := radius_lt W H n
      unfold Probe.Short at s
      unfold Probe.FitsBits
      omega
    exact ⟨p,q,small p hp,small q hq,yes⟩

#print axioms radius_lt
#print axioms bits_iff
end PalletLoading.Support
