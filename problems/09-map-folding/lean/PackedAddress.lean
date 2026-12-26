import Std

/-! Arithmetic layout of the finite chart. -/
namespace Morgan.Packed

def width (n : Nat) := 2*n+1
def base (n : Nat) := 2*width n + 1

def addr (n k i j s : Nat) :=
  let B := base n
  n + (((k*B+i)*B+j)*B+s)

def last (n : Nat) := addr n (2*n) 0 0 0

def anchor (n p : Nat) := (p-n)/base n/base n/base n
def first (n p : Nat) := ((p-n)/base n/base n)%base n
def final (n p : Nat) := ((p-n)/base n)%base n
def acc (n p : Nat) := (p-n)%base n

structure Small (n k i j s : Nat) : Prop where
  anc : k < 2*n
  lo : i ≤ width n
  hi : j ≤ width n
  bal : s < base n

variable {k i j s n B x y z a : Nat}

theorem div (h : x < B) (z : Nat) : (z*B+x)/B = z := by
  rw [Nat.mul_comm z B,Nat.mul_add_div (by omega),Nat.div_eq_of_lt h,Nat.add_zero]
theorem rem (h : x < B) (z : Nat) : (z*B+x)%B = x := by
  rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt h]

theorem word_lt (h : x < B) (e : z < y) : z*B+x < y*B := by
  have t := Nat.mul_le_mul_right B (show z+1 ≤ y from e)
  rw [Nat.succ_mul] at t
  omega

theorem Small.bounds (h : Small n k i j s) :
    n ≤ addr n k i j s ∧ addr n k i j s < last n := by
  have ib : i < base n := by unfold base; have := h.lo; omega
  have jb : j < base n := by unfold base; have := h.hi; omega
  have t := word_lt h.bal (word_lt jb (word_lt ib h.anc))
  simp only [addr,last,Nat.add_zero]
  omega

theorem Small.decode (h : Small n k i j s) :
    let p := addr n k i j s
    anchor n p = k ∧ first n p = i ∧ final n p = j ∧ acc n p = s := by
  have ib : i < base n := by unfold base; have := h.lo; omega
  have jb : j < base n := by unfold base; have := h.hi; omega
  simp only [addr,anchor,first,final,acc,Nat.add_sub_cancel_left,
    div h.bal,div jb,div ib,rem h.bal,rem jb,rem ib,true_and]

theorem choice (h : a < 7*base n*base n) : a/7/base n < base n := by
  rw [Nat.div_lt_iff_lt_mul (by unfold base; omega),Nat.div_lt_iff_lt_mul (by decide)]
  rw [Nat.mul_assoc 7,Nat.mul_comm 7] at h
  exact h

def alternative (n m z t : Nat) := (t*base n+z)*7+m

theorem choose (m : Nat) (hm : m < 7) (hz : z < base n) (ht : x < base n) :
    let a := alternative n m z x
    a < 7*base n*base n ∧ a%7 = m ∧ a/7%base n = z ∧ a/7/base n = x := by
  have h := word_lt hm (word_lt hz ht)
  simp only [alternative,div hm,rem hm,rem hz,div hz]
  rw [Nat.mul_assoc 7,Nat.mul_comm 7]
  exact ⟨h,by simp⟩

end Morgan.Packed
