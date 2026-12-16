import PinnedWords

/-! Correctness of the two designated cuts. With a false input,
signal 1 cannot be below the threshold. With a true input, signal
5 cannot be below it. Neither proof assumes a template order. -/
namespace ThreeRows.Pins
open Encoding Stamps Transmission Ports

theorem avoid {a b c d : Nat} (h : EvenPair (a,b) (c,d)) :
    ¬ (a < c ∧ c < b ∧ b < d) ∧ ¬ (a < d ∧ d < b ∧ b < c) ∧
    ¬ (b < c ∧ c < a ∧ a < d) ∧ ¬ (b < d ∧ d < a ∧ a < c) ∧
    ¬ (c < a ∧ a < d ∧ d < b) ∧ ¬ (c < b ∧ b < d ∧ d < a) ∧
    ¬ (d < a ∧ a < c ∧ c < b) ∧ ¬ (d < b ∧ b < c ∧ c < a) := by
  by_cases x : a < c <;> by_cases y : a < d <;> by_cases z : b < c <;>
    by_cases w : b < d <;> simp [EvenPair,mix,parity,x,y,z,w] at h <;> omega

structure LocalPin (b : Bool) (r : Rank) : Prop where
  inj : InjectiveOn 10 r
  first : ∀ i < 10, 0 < i → r 0 < r i
  path : ∀ i < 9, if pin b i then r i < r (i+1) else r (i+1) < r i
  pages : ∀ i < 9, ∀ j < 9, i ≠ j → i%2 = j%2 →
    EvenPair (r i,r (i+1)) (r j,r (j+1))

variable {r : Rank} {b : Bool}

theorem LocalPin.distinct (h : LocalPin b r) {i j : Nat}
    (d : i ≠ j) (hi : i < 10 := by decide) (hj : j < 10 := by decide) : r i ≠ r j :=
  fun e => d (h.inj _ hi _ hj e)

theorem off (h : LocalPin false r) : r 7 < r 1 := by
  have d21 : r 2 < r 1 := h.path 1 (by decide)
  have d32 : r 3 < r 2 := h.path 2 (by decide)
  have d43 : r 4 < r 3 := h.path 3 (by decide)
  have d45 : r 4 < r 5 := h.path 4 (by decide)
  have d56 : r 5 < r 6 := h.path 5 (by decide)
  have d67 : r 6 < r 7 := h.path 6 (by decide)
  apply Nat.lt_of_not_ge
  intro bad
  have ne := h.distinct (i := 1) (j := 7) (by decide)
  have a : r 5 < r 1 := by
    have := h.first 4 (by decide) (by decide)
    have := h.distinct (i := 1) (j := 5) (by decide)
    have := (avoid (h.pages 0 (by decide) 4 (by decide) (by decide) (by decide))).1
    simp only [Nat.reduceAdd] at this
    omega
  have c : r 1 < r 6 := by
    have := h.first 6 (by decide) (by decide)
    have := h.distinct (i := 1) (j := 6) (by decide)
    have := (avoid (h.pages 0 (by decide) 6 (by decide) (by decide) (by decide))).1
    simp only [Nat.reduceAdd] at this
    omega
  have e : r 3 < r 5 := by
    have := h.distinct (i := 3) (j := 5) (by decide)
    have := (avoid (h.pages 3 (by decide) 5 (by decide) (by decide) (by decide))).2.2.1
    simp only [Nat.reduceAdd] at this
    omega
  have g : r 5 < r 2 := by
    have := h.distinct (i := 2) (j := 5) (by decide)
    have := (avoid (h.pages 1 (by decide) 5 (by decide) (by decide) (by decide))).2.2.1
    simp only [Nat.reduceAdd] at this
    omega
  have := (avoid (h.pages 4 (by decide) 2 (by decide) (by decide) (by decide))).2.1
  simp only [Nat.reduceAdd] at this
  omega

theorem on (h : LocalPin true r) : r 7 < r 5 := by
  have d12 : r 1 < r 2 := h.path 1 (by decide)
  have d32 : r 3 < r 2 := h.path 2 (by decide)
  have d43 : r 4 < r 3 := h.path 3 (by decide)
  have d45 : r 4 < r 5 := h.path 4 (by decide)
  have d65 : r 6 < r 5 := h.path 5 (by decide)
  have d67 : r 6 < r 7 := h.path 6 (by decide)
  apply Nat.lt_of_not_ge
  intro bad
  have ne := h.distinct (i := 5) (j := 7) (by decide)
  have a : r 6 < r 4 := by
    have := h.distinct (i := 4) (j := 6) (by decide)
    have := (avoid (h.pages 4 (by decide) 6 (by decide) (by decide) (by decide))).1
    simp only [Nat.reduceAdd] at this
    omega
  have c : r 3 < r 5 := by
    have := h.distinct (i := 3) (j := 5) (by decide)
    have := (avoid (h.pages 5 (by decide) 3 (by decide) (by decide) (by decide))).2.2.2.1
    simp only [Nat.reduceAdd] at this
    omega
  have e : r 2 < r 5 := by
    have := h.distinct (i := 2) (j := 5) (by decide)
    have := (avoid (h.pages 4 (by decide) 2 (by decide) (by decide) (by decide))).2.1
    simp only [Nat.reduceAdd] at this
    omega
  have g : r 1 < r 6 := by
    have := h.first 6 (by decide) (by decide)
    have := h.distinct (i := 1) (j := 6) (by decide)
    have := (avoid (h.pages 0 (by decide) 6 (by decide) (by decide) (by decide))).1
    simp only [Nat.reduceAdd] at this
    omega
  have := (avoid (h.pages 1 (by decide) 5 (by decide) (by decide) (by decide))).2.1
  simp only [Nat.reduceAdd] at this
  omega

end ThreeRows.Pins
