import Std

namespace Quartic.Region

/-- The graph argument uses this relation only for even lengths.
    Use the corresponding interval also at an odd right endpoint. -/
def Level (n k : Nat) : Prop :=
  (k = 3 ∧ 16 ≤ n ∧ n < 28) ∨
  (k = 4 ∧ 28 ≤ n ∧ n < 48) ∨
  (k = 5 ∧ 48 ≤ n ∧ n < 72) ∨
  (k = 6 ∧ 72 ≤ n ∧ n < 88) ∨
  (k = 7 ∧ 88 ≤ n ∧ n < 112) ∨
  (k = 8 ∧ 112 ≤ n ∧ n < 136) ∨
  (k = 9 ∧ 136 ≤ n ∧ n < 152) ∨
  (10 ≤ k ∧ 24 * k ≤ n + 88 ∧ n + 88 < 24 * k + 24)

theorem existsLevel {n : Nat} (lower : 16 ≤ n) : ∃ k, Level n k := by
  by_cases h : n < 152
  · by_cases a : n < 28
    · exact ⟨3, Or.inl ⟨rfl, lower, a⟩⟩
    by_cases b : n < 48
    · exact ⟨4, Or.inr (Or.inl ⟨rfl, by omega, b⟩)⟩
    by_cases c : n < 72
    · exact ⟨5, Or.inr (Or.inr (Or.inl ⟨rfl, by omega, c⟩))⟩
    by_cases d : n < 88
    · refine ⟨6, ?_⟩
      unfold Level
      omega
    by_cases e : n < 112
    · refine ⟨7, ?_⟩
      unfold Level
      omega
    by_cases f : n < 136
    · refine ⟨8, ?_⟩
      unfold Level
      omega
    refine ⟨9, ?_⟩
    unfold Level
    omega
  · refine ⟨(n+88)/24, ?_⟩
    unfold Level
    omega

set_option maxHeartbeats 900000 in
theorem monotone {n k m h : Nat} (a : Level n k) (b : Level m h)
    (smaller : m ≤ n) : h ≤ k := by
  unfold Level at a b
  omega

theorem step {n k : Nat} (a : Level n k) (lower : 40 ≤ n) :
    ∃ j, Level (n-24) j ∧ j+1 ≤ k := by
  obtain ⟨j, b⟩ := existsLevel (n := n-24) (by omega)
  have hm := monotone a b (by omega)
  refine ⟨j,b,?_⟩
  unfold Level at a b
  omega

/-- A shorter candidate saving 24 edges per lost level remains eligible. -/
theorem permit {n k m h j : Nat} (a : Level n k) (b : Level m h)
    (save : m + 24*j ≤ n) : h+j ≤ k := by
  induction j generalizing n k with
  | zero => exact monotone a b (by omega)
  | succ j ih =>
    have hm : 16 ≤ m := by unfold Level at b; omega
    obtain ⟨r,c,g⟩ := step a (by omega)
    have ht := ih c (by omega)
    omega

set_option maxHeartbeats 1000000 in
theorem shortcut {n k m h : Nat} (a : Level n k) (b : Level m h)
    (lower : 28 ≤ n) (length : 2*m ≤ n+8) : h+1 ≤ k := by
  unfold Level at a b
  omega

set_option maxHeartbeats 1000000 in
theorem firstBall {n k m h : Nat} (a : Level n k) (b : Level m h)
    (lower : 88 ≤ n) (length : 2*m ≤ n+16) : h+2 ≤ k := by
  unfold Level at a b
  omega

set_option maxHeartbeats 1000000 in
theorem secondBall {n k m h : Nat} (a : Level n k) (b : Level m h)
    (lower : 136 ≤ n) (length : 2*m ≤ n+24) : h+3 ≤ k := by
  unfold Level at a b
  omega

theorem manyBalls {n k m h i : Nat} (a : Level n k) (b : Level m h)
    (radius : 56*(i+1) ≤ n)
    (length : 2*m ≤ n+8*i+8 ∨ m ≤ 12*i+6) : h+(i+1) ≤ k :=
  permit a b (by omega)

theorem room {n k i : Nat} (a : Level n k)
    (large : 304 ≤ n) (radius : 56*(i+1) ≤ n) :
    3+i ≤ k := by
  unfold Level at a
  omega

/-- Here L is one less than the per-root scale 3^(k-1). -/
theorem rootedCost (z m a e b b' p t o L : Nat)
    (charge : 2*z + m ≤ L*m + m + 2*a)
    (many : 2*a ≤ m)
    (internal : z + a ≤ e + m)
    (cuts : b' + 2*m + 2*e ≤ b + 4*z)
    (total : b = p+t+o) (roots : m ≤ o+t) :
    2*z ≤ (L+1)*(o+t) ∧ b' ≤ p+(L+1)*(o+t) := by
  simp only [Nat.add_mul, Nat.one_mul]
  have := Nat.mul_le_mul_left L roots
  omega

theorem layerOne (n p m b e f : Nat)
    (missing : p ≤ m+1) (budget : b ≤ 10)
    (edges : 4*m ≤ p+b+e+f)
    (matching : 2*e ≤ p) (forest : 2*f+p ≤ 2*n) :
    3*p ≤ n+14 := by omega

theorem layerTwo (a n p b e f : Nat)
    (first : 3*p ≤ a+14) (budget : b ≤ 10)
    (edges : 4*a ≤ p+b+e+f)
    (inside : 2*e+p ≤ 2*a) (forest : 2*f+p ≤ 2*n) :
    9*p ≤ n+52 := by omega

theorem radiusGrowth (a n p t : Nat)
    (budget : t ≤ 10) (start : 174 ≤ a)
    (account : 32*n+30*(p+t)+32*a ≥ 120*a+32*p) :
    5*a ≤ 2*n := by omega

theorem expand (b : Nat → Nat) (r : Nat) (start : 174 ≤ b 0)
    (next : ∀ i, i < r → 174 ≤ b i → 5*b i ≤ 2*b (i+1)) :
    174 ≤ b r ∧ 5^r*b 0 ≤ 2^r*b r := by
  induction r with
  | zero => simp [start]
  | succ r ih =>
    obtain ⟨lo, bound⟩ := ih (fun i h => next i (by omega))
    have h := next r (by omega) lo
    refine ⟨by omega, ?_⟩
    calc
      5^(r+1)*b 0 = 5*(5^r*b 0) := by rw [Nat.pow_succ, Nat.mul_comm (5^r), Nat.mul_assoc]
      _ ≤ 5*(2^r*b r) := Nat.mul_le_mul_left _ bound
      _ = 2^r*(5*b r) := by rw [← Nat.mul_assoc, Nat.mul_comm 5, Nat.mul_assoc]
      _ ≤ 2^r*(2*b (r+1)) := Nat.mul_le_mul_left _ h
      _ = 2^(r+1)*b (r+1) := by rw [Nat.pow_succ, Nat.mul_assoc]

end Quartic.Region
