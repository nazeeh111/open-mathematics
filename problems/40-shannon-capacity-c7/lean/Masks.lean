import Words

namespace Seven
set_option maxHeartbeats 900000
set_option exponentiation.threshold 20000

/-- First t bits in every period of length q. -/
def stripe (q t : Nat) : Nat := ((2^P - 1) / (2^q - 1)) * (2^t - 1)
def Repeats (m q t : Nat) : Prop :=
  m % 2^q = 2^t - 1 ∧ m >>> q = m % 2^(P-q)
def Axis (s : Nat) := s = 1 ∨ s = 7 ∨ s = 49 ∨ s = 343 ∨ s = 2401

theorem stripes {s : Nat} (hs : Axis s) :
    Repeats (stripe (7*s) s) (7*s) s ∧
    Repeats (stripe (7*s) (6*s)) (7*s) (6*s) := by
  rcases hs with rfl|rfl|rfl|rfl|rfl <;> unfold Repeats <;> decide +kernel

theorem stripe_bit {m q t : Nat} (h : Repeats m q t) (hq : 0 < q)
    (i : Nat) (hi : i < P) :
    m.testBit i = decide (i % q < t) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < q
    · have e := congrArg (fun x : Nat => x.testBit i) h.1
      simpa only [Nat.testBit_mod_two_pow, decide_eq_true small, Bool.true_and,
        Nat.testBit_two_pow_sub_one, Nat.mod_eq_of_lt small] using e
    · have e := congrArg (fun x : Nat => x.testBit (i-q)) h.2
      have le : q ≤ i := by omega
      have up : i-q < P-q := by omega
      simp only [Nat.testBit_shiftRight, Nat.add_sub_of_le le, Nat.testBit_mod_two_pow,
        decide_eq_true up, Bool.true_and] at e
      rw [e, ih (i-q) (by omega) (by omega)]
      have r : (i-q)%q = i%q := by
        conv => rhs; rw [← Nat.sub_add_cancel le, Nat.add_mod_right]
      rw [r]

def moved (s m : Nat) : Nat :=
  let one := stripe (7*s) s
  let six := stripe (7*s) (6*s)
  let full := 2^P-1
  (((m <<< s) &&& (full ^^^ one)) ||| ((m >>> (6*s)) &&& one)) |||
  (((m >>> s) &&& six) ||| ((m <<< (6*s)) &&& (full ^^^ six)))

def mix (x y s : Nat) := x / s * s + y % s

theorem advance {m s x y : Nat} (hs : Axis s) (hx : x < P) (_hy : y < P)
    (h : Adj (x / s % 7) (y / s % 7))
    (hbit : m.testBit (mix x y s) = true) (ne : mix x y (7*s) ≠ mix x y s) :
    (moved s m).testBit (mix x y (7*s)) = true := by
  let u := mix x y s
  let v := mix x y (7*s)
  have pos : 0 < 7*s := by rcases hs with rfl|rfl|rfl|rfl|rfl <;> decide
  have small : v < P := by
    dsimp [v,mix]
    unfold P at hx ⊢
    rcases hs with rfl|rfl|rfl|rfl|rfl <;> omega
  have key : (s ≤ v ∧ v-s = u ∧ ¬ v % (7*s) < s) ∨
      (6*s+v = u ∧ v % (7*s) < s) ∨
      (s+v = u ∧ v % (7*s) < 6*s) ∨
      (6*s ≤ v ∧ v-6*s = u ∧ ¬ v % (7*s) < 6*s) := by
    let t := x / (7*s) * (7*s) + y % s
    have a : u = t+(x/s%7)*s := by
      dsimp [u,t,mix]
      rcases hs with rfl|rfl|rfl|rfl|rfl <;> omega
    have b : v = t+(y/s%7)*s := by
      dsimp [v,t,mix]
      rcases hs with rfl|rfl|rfl|rfl|rfl <;> omega
    have bound : y%s < s := Nat.mod_lt _ (by omega)
    have c : v%(7*s) = y%s+(y/s%7)*s := by
      dsimp [v,mix]
      rcases hs with rfl|rfl|rfl|rfl|rfl <;> omega
    change v ≠ u at ne
    rcases h with h|h|h|⟨h,h'⟩|⟨h,h'⟩
    · rw [h] at a
      omega
    · left
      rw [← h,Nat.add_mul,Nat.one_mul] at b c
      omega
    · right; right; left
      rw [← h,Nat.add_mul,Nat.one_mul] at a
      have yb : y/s%7 ≤ 5 := by omega
      have ub := Nat.mul_le_mul_right s yb
      omega
    · right; right; right
      rw [h,Nat.zero_mul] at a
      rw [h'] at b c
      omega
    · right; left
      rw [h] at a
      rw [h',Nat.zero_mul] at b c
      omega
  change m.testBit u = true at hbit
  change (moved s m).testBit v = true
  simp only [moved, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    stripe_bit (stripes hs).1 pos v small, stripe_bit (stripes hs).2 pos v small,
    decide_eq_true small]
  simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.true_xor,Bool.not_eq_true',
    decide_eq_true_eq,decide_eq_false_iff_not,ge_iff_le]
  rcases key with ⟨p,e,t⟩|⟨e,t⟩|⟨e,t⟩|⟨p,e,t⟩
  · exact Or.inl (Or.inl ⟨⟨p,by rwa [e]⟩,t⟩)
  · exact Or.inl (Or.inr ⟨by rwa [e],t⟩)
  · exact Or.inr (Or.inl ⟨by rwa [e],t⟩)
  · exact Or.inr (Or.inr ⟨⟨p,by rwa [e]⟩,t⟩)

/-- Words reached using at least one nontrivial cyclic displacement. -/
def punctured (m : Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let z := punctured m i
    z ||| moved (7^i) (m ||| z)

theorem reach {m x y : Nat} (hx : x < P) (hy : y < P)
    (hm : m.testBit x = true) (h : Near x y) (i : Nat) (hi : i ≤ 5)
    (ne : mix x y (7^i) ≠ x) :
    (punctured m i).testBit (mix x y (7^i)) = true := by
  induction i with
  | zero => simp [mix] at ne; omega
  | succ i ih =>
    have p : i<5 := by omega
    have ax : Axis (7^i) := by
      have t : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
      rcases t with rfl|rfl|rfl|rfl|rfl <;> simp [Axis]
    rw [Nat.pow_succ, Nat.mul_comm _ 7] at ne ⊢
    simp only [punctured, Nat.testBit_or, Bool.or_eq_true]
    by_cases e : mix x y (7 * 7^i) = mix x y (7^i)
    · left
      rw [e] at ne ⊢
      exact ih (by omega) ne
    · right
      apply advance ax hx hy (h i p) _ e
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases eq : mix x y (7^i) = x
      · exact Or.inl (by rwa [eq])
      · exact Or.inr (ih (by omega) eq)

def halo (m : Nat) := m ||| punctured m 5

theorem reached {m x y : Nat} (hx : x < P) (hy : y < P)
    (hm : m.testBit x = true) (h : Near x y) (ne : y ≠ x) :
    (punctured m 5).testBit y = true := by
  have e : mix x y (7^5) = y := by
    change x/P*P+y%P=y
    rw [Nat.div_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.zero_mul,Nat.zero_add]
  simpa only [e] using reach hx hy hm h 5 (by decide) (by rwa [e])

theorem contact {m x y : Nat} (hx : x < P) (hy : y < P)
    (hm : m.testBit x = true) (h : Near x y) :
    (halo m).testBit y = true := by
  rw [halo,Nat.testBit_or,Bool.or_eq_true]
  by_cases e : y=x
  · exact Or.inl (by rwa [e])
  · exact Or.inr (reached hx hy hm h e)

theorem disjoint {a b i : Nat} (hz : a &&& b = 0)
    (ha : a.testBit i = true) (hb : b.testBit i = true) : False := by
  have h := congrArg (fun x : Nat => x.testBit i) hz
  simp [Nat.testBit_and,ha,hb] at h

end Seven
