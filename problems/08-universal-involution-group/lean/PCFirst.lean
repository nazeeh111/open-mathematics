import PCMask

/-!
Index of the first nonzero bit in a 268-bit word. For k in [0,268),
the residues of 2^(k+1)−1 modulo 269 are distinct. Only this small
lookup table needs kernel evaluation. Its input identity is proved
for every natural number with a nonzero bit in range.
-/

namespace UniversalInvolutionGroup.PC

private def lookup (y : Nat) :=
  (0x42a19e48724bcd308829928bef403a656c8977150b04b8298052f506821809a1a2dcf88a663bcb8555e964e84c20c18ee610b8a94af6558389e091eb04469b628d488b8489f4cc8b6bb3612f04b175685613af8f45a391d5464d10908c907591e142624f860342b74a9838f77fab05a0f41141d60a648f950c26a0903c9c7e319f2367091602b91ca495c7e6e99c5e8c7236022ce35c2908f12425ca45e032d5da57820a018bf199ed965b5e1cc80760b291544e1e089884348195ad084aacc4c7938a88406358a813c197406dfc2c40ba990a769875f6f87040070ad6e0b9c6103520c8e5102bb2060b19329763f0aaa476c347b5528253807d609d73bf500c7693e9be376db88d2460240862ba0a0e91c9337abdcc7f68b79b468018c0268d37395a0d901048dacf009b0010b >>> (9 * (y % 269))) % 512

def first (x : Nat) := lookup (x ^^^ (x-1))

set_option maxRecDepth 20000 in
theorem lookup_ok : ∀ i : Ix, lookup (2^(i.val+1)-1) = i.val := by
  decide +kernel

theorem split_first_bit {x i : Nat} (b : x.testBit i = true) (ab : Above i x) :
    low (i+1) x = 2^i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [low, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy j i with h|e|h
  · have hn : x.testBit j = false := Bool.eq_false_iff.mpr
      (fun e => Nat.not_le_of_lt h (ab _ e))
    simp [hn,Nat.ne_of_gt h]
  · simp [e,b]
  · simp [Nat.not_lt_of_le h,Nat.ne_of_lt h]

theorem decrement_mask {x i : Nat} (e : low (i+1) x = 2^i) :
    x ^^^ (x-1) = 2^(i+1)-1 := by
  have h := Nat.mod_add_div x (2^(i+1))
  change x % 2^(i+1) = 2^i at e
  rw [e,Nat.add_comm] at h
  let a := x/2^(i+1)
  have up : 2^i < 2^(i+1) := by
    rw [Nat.pow_succ]; have := Nat.two_pow_pos i; omega
  have one := Nat.two_pow_pos i
  have e₁ : x = 2^(i+1)*a + 2^i := h.symm
  have e₂ : x-1 = 2^(i+1)*a + (2^i-1) := by omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor,e₂,e₁,Nat.testBit_two_pow_mul_add a up,
    Nat.testBit_two_pow_mul_add a (by omega : 2^i-1 < 2^(i+1)),
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy j i with h|e|h
  · simp [h,Nat.ne_of_gt h,show j < i+1 by omega]
  · simp [e]
  · simp [Nat.not_lt_of_le h]

theorem some_bit {x n : Nat} (h : low n x ≠ 0) :
    ∃ i : Nat, i < n ∧ x.testBit i = true ∧ Above i x := by
  have find (n : Nat) : Above n x ∨
      ∃ i : Nat, i < n ∧ x.testBit i = true ∧ Above i x := by
    induction n with
    | zero => exact Or.inl (Above.start _)
    | succ n ih =>
      rcases ih with none|⟨i,hi,b,a⟩
      · cases e : x.testBit n
        · left
          intro k hk
          have nk := none k hk
          have ne : n ≠ k := by intro eq; subst k; simp [e] at hk
          omega
        · exact Or.inr ⟨n,Nat.lt_succ_self n,e,none⟩
      · exact Or.inr ⟨i,Nat.lt_succ_of_lt hi,b,a⟩
  rcases find n with a|e
  · exfalso
    apply h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [low,Nat.testBit_mod_two_pow]
    by_cases hk : k < n
    · have hn : x.testBit k = false :=
        Bool.eq_false_iff.mpr (fun e => Nat.not_le_of_lt hk (a _ e))
      simp [hn]
    · simp [hk]
  · exact e

theorem first_spec {x n : Nat} (bound : n ≤ 268) (h : low n x ≠ 0) :
    first x < n ∧ low (first x + 1) x = 2^(first x) ∧ x.testBit (first x) = true := by
  obtain ⟨i,hi,b,a⟩ := some_bit h
  have e := split_first_bit b a
  have hf : first x = i := by
    rw [first,decrement_mask e]
    exact lookup_ok ⟨i,Nat.lt_of_lt_of_le hi bound⟩
  rw [hf];exact ⟨hi,e,b⟩

theorem unpack_above {x i : Nat} (e : low (i+1) x = 2^i) :
    Above (i+1) (x ^^^ 2^i) := by
  rw [← e]
  exact high_above _ _

end UniversalInvolutionGroup.PC
