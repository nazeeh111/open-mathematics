import Std

namespace OddFold

/-- A width 2r+1 palindrome is represented by coefficients on both sides of
its middle position. Reflection sends position i to 2r-i. -/
def palindrome (r : Nat) (a : Nat → Bool) : Prop :=
  ∀ i, i ≤ 2*r → a i = a (2*r-i)

def intersect (a b : Nat → Bool) (i : Nat) := a i && b i

/-- XOR over the symmetric interval of radius k around the middle coefficient.
For k=r this is evaluation at 1 of a polynomial of width 2r+1 over F₂. -/
def parity (r : Nat) (a : Nat → Bool) : Nat → Bool
  | 0 => a r
  | k+1 => a (r-(k+1)) ^^ parity r a k ^^ a (r+(k+1))

/-- Evaluate the ordinary coefficient list on a contiguous interval at one. -/
def intervalParity (a : Nat → Bool) (i : Nat) : Nat → Bool
  | 0 => false
  | n+1 => intervalParity a i n ^^ a (i+n)

private theorem xor_assoc (u v w : Bool) : ((u ^^ v) ^^ w) = (u ^^ (v ^^ w)) := by
  cases u <;> cases v <;> cases w <;> decide

private theorem peel (a : Nat → Bool) (i n : Nat) :
    intervalParity a i (n+1) = (a i ^^ intervalParity a (i+1) n) := by
  induction n with
  | zero => cases h : a i <;> simp [intervalParity, h]
  | succ n ih =>
    rw [intervalParity, ih, intervalParity, xor_assoc, show i+(n+1) = i+1+n by omega]

theorem parity_eq_interval (r : Nat) (a : Nat → Bool) (k : Nat) (hk : k ≤ r) :
    parity r a k = intervalParity a (r-k) (2*k+1) := by
  induction k with
  | zero => simp [parity, intervalParity]
  | succ k ih =>
    have len : 2*(k+1)+1 = (2*k+1)+1+1 := by omega
    rw [len, intervalParity, peel, parity, ih (by omega)]
    have idx : r-(k+1)+1 = r-k := by omega
    have last : r-(k+1)+(2*k+1+1) = r+(k+1) := by omega
    rw [idx, last]

theorem parity_center (r : Nat) (a : Nat → Bool) (h : palindrome r a)
    (k : Nat) (hk : k ≤ r) : parity r a k = a r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [parity, ih (by omega)]
    have he := h (r-(k+1)) (by omega)
    have : 2*r-(r-(k+1)) = r+(k+1) := by omega
    rw [this] at he
    rw [he]
    cases a r <;> cases a (r+(k+1)) <;> decide

theorem palindrome_intersection (r : Nat) (a b : Nat → Bool)
    (ha : palindrome r a) (hb : palindrome r b) :
    palindrome r (intersect a b) := by
  intro i hi
  unfold intersect
  rw [ha i hi, hb i hi]

theorem product_parity_eq_intersection (r : Nat) (a b : Nat → Bool)
    (ha : palindrome r a) (hb : palindrome r b) :
    (parity r a r && parity r b r) = parity r (intersect a b) r := by
  rw [parity_center r a ha r (by omega), parity_center r b hb r (by omega),
      parity_center r _ (palindrome_intersection r a b ha hb) r (by omega)]
  rfl

/-- Evaluate ad+cb+H((a∩d)+(c∩b)) at 1, using H(1)=1
for the all-ones polynomial of odd width. -/
theorem second_difference_at_one (r : Nat) (a b c d : Nat → Bool)
    (ha : palindrome r a) (hb : palindrome r b)
    (hc : palindrome r c) (hd : palindrome r d) :
    (((parity r a r && parity r d r) ^^ (parity r c r && parity r b r)) ^^
    (parity r (intersect a d) r ^^ parity r (intersect c b) r)) = false := by
  rw [product_parity_eq_intersection r a d ha hd, product_parity_eq_intersection r c b hc hb]
  cases parity r (intersect a d) r <;> cases parity r (intersect c b) r <;> decide

#print axioms second_difference_at_one

end OddFold
