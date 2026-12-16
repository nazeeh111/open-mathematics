import Words

/-! A specification in rational cuts. Only natural numbers and finite
functions occur here, independently of the internal representation of a
code as a list of blocks. -/
namespace C7
set_option exponentiation.threshold 1000000

def Code (m d : Nat) : Prop :=
  ∃ f : Fin m → Fin d → Fin 7, ∀ i j, i ≠ j → ∃ k,
    let r := ((f i k).val + 7 - (f j k).val) % 7
    r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5

/-- For a nonnegative rational a / b, the lower cut of the supremum of
m^(1/d) over the possible code sizes m and positive lengths d. -/
def BelowCapacity (a b : Nat) : Prop :=
  0 < b ∧ ∃ d m : Nat, 0 < d ∧ Code m d ∧ a^d < m * b^d

theorem fromDistance {d m : Nat}
    (h : ∃ f : Fin m → Fin d → Fin 7, ∀ i j, i ≠ j → ∃ k,
      1 < Seven.dist (f i k) (f j k)) : Code m d := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f, ?_⟩
  intro i j hij
  obtain ⟨k,hk⟩ := hf i j hij
  refine ⟨k, ?_⟩
  have hi := (f i k).isLt
  have hj := (f j k).isLt
  unfold Seven.dist at hk
  dsimp only
  omega

theorem fromBracket {a m : Nat} (code : Code m 700)
    (bound : a^700 < m * 10^21000) : BelowCapacity a (10^30) := by
  refine ⟨by decide,700,m,by decide,code,?_⟩
  rw [← Nat.pow_mul]
  exact bound

end C7
