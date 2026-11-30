import Std

namespace BitWitness

/-- The high bit of the residue modulo sixteen. -/
def high (coefficient x offset : Nat) : Prop :=
  8 ≤ (coefficient * x + offset) % 16

private theorem flip {coefficient step x offset : Nat}
    (h : coefficient * step = 8) :
    high coefficient (x + step) offset ↔ ¬ high coefficient x offset := by
  unfold high
  rw [Nat.mul_add, h]
  have hsum : coefficient * x + 8 + offset = coefficient * x + offset + 8 :=
    Nat.add_right_comm _ _ _
  rw [hsum, ← Nat.mod_add_mod (coefficient * x + offset) 16 8]
  have check : ∀ a : Fin 16, 8 ≤ (a.val + 8) % 16 ↔ ¬ 8 ≤ a.val := by decide
  exact check ⟨_, Nat.mod_lt _ (by decide)⟩

private theorem stable {coefficient step x offset : Nat}
    (h : 16 ∣ coefficient * step) :
    high coefficient (x + step) offset ↔ high coefficient x offset := by
  obtain ⟨multiple, hm⟩ := h
  unfold high
  rw [Nat.mul_add, hm]
  have hsum : coefficient * x + 16 * multiple + offset =
      coefficient * x + offset + 16 * multiple := Nat.add_right_comm _ _ _
  rw [hsum, Nat.add_mul_mod_self_left]

private theorem stableChoice {coefficient step x offset increment : Nat}
    (h : 16 ∣ coefficient * step)
    (choice : increment = 0 ∨ increment = step) :
    high coefficient (x + increment) offset ↔ high coefficient x offset := by
  rcases choice with (rfl | rfl)
  · rw [Nat.add_zero]
  · exact stable h

private theorem upperOfChoice {a b : Nat} (choice : a = 0 ∨ a = b) :
    a ≤ b := by
  rcases choice with (rfl | rfl)
  · exact Nat.zero_le _
  · exact Nat.le_refl _

private theorem indexCases (i : Nat) (hi : i < 4) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with (h | h)
  · exact Or.inr (Or.inr (Or.inr h))
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with (h | h)
  · exact Or.inr (Or.inr (Or.inl h))
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with (h | h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))

private theorem choose {coefficient step x offset : Nat}
    (h : coefficient * step = 8) (want : Bool) :
    ∃ increment, (increment = 0 ∨ increment = step) ∧
      (high coefficient (x + increment) offset ↔ want = true) := by
  change ∃ increment, (increment = 0 ∨ increment = step) ∧
      (high coefficient (x + increment) offset ↔ want = true)
  letI : Decidable (high coefficient x offset) :=
    Nat.decLe 8 ((coefficient * x + offset) % 16)
  by_cases hx : high coefficient x offset
  · cases want
    · refine ⟨step, Or.inr rfl, ?_⟩
      exact ⟨fun hh => False.elim ((flip h).mp hh hx),
        fun hw => Bool.noConfusion hw⟩
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [Nat.add_zero]
      exact ⟨fun _ => rfl, fun _ => hx⟩
  · cases want
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [Nat.add_zero]
      exact ⟨fun hh => False.elim (hx hh), fun hw => Bool.noConfusion hw⟩
    · refine ⟨step, Or.inr rfl, ?_⟩
      exact ⟨fun _ => rfl, fun _ => (flip h).mpr hx⟩

/-- Four affine reads with respective coefficients one, two, four and eight
can be assigned arbitrary high bits in every interval of sixteen integers. -/
theorem control (start : Nat) (offset : Nat → Nat) (want : Nat → Bool) :
    ∃ x, start ≤ x ∧ x < start + 16 ∧
      ∀ i, i < 4 → (high (2 ^ i) x (offset i) ↔ want i = true) := by
  obtain ⟨d₃, hd₃, bit₃⟩ := choose (x := start) (offset := offset 3)
    (show 8 * 1 = 8 by rfl) (want 3)
  obtain ⟨d₂, hd₂, bit₂⟩ := choose (x := start + d₃) (offset := offset 2)
    (show 4 * 2 = 8 by rfl) (want 2)
  obtain ⟨d₁, hd₁, bit₁⟩ := choose (x := start + d₃ + d₂) (offset := offset 1)
    (show 2 * 4 = 8 by rfl) (want 1)
  obtain ⟨d₀, hd₀, bit₀⟩ := choose (x := start + d₃ + d₂ + d₁)
    (offset := offset 0) (show 1 * 8 = 8 by rfl) (want 0)
  refine ⟨start + d₃ + d₂ + d₁ + d₀, ?_, ?_, ?_⟩
  · exact Nat.le_trans (Nat.le_add_right start d₃)
      (Nat.le_trans (Nat.le_add_right _ d₂)
        (Nat.le_trans (Nat.le_add_right _ d₁) (Nat.le_add_right _ d₀)))
  · have le15 : start + d₃ + d₂ + d₁ + d₀ ≤ start + 1 + 2 + 4 + 8 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add_left (upperOfChoice hd₃) start) (upperOfChoice hd₂))
        (upperOfChoice hd₁)) (upperOfChoice hd₀)
    exact Nat.lt_of_le_of_lt le15 (Nat.lt_succ_self _)
  intro i hi
  have cases_i := indexCases i hi
  rcases cases_i with (rfl | rfl | rfl | rfl)
  · exact bit₀
  · exact (stableChoice (show 16 ∣ 2 * 8 by decide) hd₀).trans bit₁
  · exact (stableChoice (show 16 ∣ 4 * 8 by decide) hd₀).trans
      ((stableChoice (show 16 ∣ 4 * 4 by decide) hd₁).trans bit₂)
  · exact (stableChoice (show 16 ∣ 8 * 8 by decide) hd₀).trans
      ((stableChoice (show 16 ∣ 8 * 4 by decide) hd₁).trans
        ((stableChoice (show 16 ∣ 8 * 2 by decide) hd₂).trans bit₃))

/-- In a history with up to four queries, each earlier read can be high
and the final read low on the same witness. -/
theorem earlierHighFinalLow (start last : Nat) (hlast : last < 4)
    (offset : Nat → Nat) :
    ∃ x, start ≤ x ∧ x < start + 16 ∧
      (∀ i, i < last → 8 ≤ (2 ^ i * x + offset i) % 16) ∧
      (2 ^ last * x + offset last) % 16 < 8 := by
  obtain ⟨x, hstart, hlength, hall⟩ := control start offset (fun i => decide (i < last))
  refine ⟨x, hstart, hlength, ?_, ?_⟩
  · intro i hi
    apply (hall i (Nat.lt_trans hi hlast)).mpr
    exact decide_eq_true hi
  · have h := (hall last hlast).mp
    have hn : ¬ high (2 ^ last) x (offset last) := by
      intro hh
      exact (Nat.lt_irrefl last) (of_decide_eq_true (h hh))
    exact Nat.lt_of_not_ge hn

/-- Reducing the affine query modulo the outer-anchor count does not change
the controlled high bit of its residue modulo sixteen. -/
theorem earlierHighFinalLowMod512 (start last : Nat) (hlast : last < 4)
    (offset : Nat → Nat) :
    ∃ x, start ≤ x ∧ x < start + 16 ∧
      (∀ i, i < last → 8 ≤ ((2 ^ i * x + offset i) % 512) % 16) ∧
      ((2 ^ last * x + offset last) % 512) % 16 < 8 := by
  obtain ⟨x, hx₀, hx₁, hprior, hlastbit⟩ := earlierHighFinalLow start last hlast offset
  refine ⟨x, hx₀, hx₁, ?_, ?_⟩
  · intro i hi
    rw [Nat.mod_mod_of_dvd _ (show 16 ∣ 512 by decide)]
    exact hprior i hi
  · rw [Nat.mod_mod_of_dvd _ (show 16 ∣ 512 by decide)]
    exact hlastbit

end BitWitness
