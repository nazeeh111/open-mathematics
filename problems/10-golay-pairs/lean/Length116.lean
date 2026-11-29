import Std

namespace Length116

/-- Place 58 ordered slots in the lower 2 positions of each block of 4,
or in the lower position of each block of 2. -/
def domino (i : Nat) := 4 * (i / 2) + i % 2
def single (i : Nat) := 2 * i

theorem order_two_mod_29 :
    2^28 % 29 = 1 ∧ ∀ k : Fin 28, k.val ≠ 0 → 2^k.val % 29 ≠ 1 := by decide

theorem domino_reflect (i : Nat) (hi : i < 58) :
    domino (57-i) = 113 - domino i := by unfold domino; omega

theorem single_reflect (i : Nat) (hi : i < 58) :
    single (57-i) = 114 - single i := by unfold single; omega

/-- Weighted pair sum over a list of possible endpoints. -/
def total (xs : List Nat) (f : Nat → Int) : Int := (xs.map f).sum

private theorem total_add (xs : List Nat) (f g : Nat → Int) :
    total xs (fun j => f j + g j) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    change (f i + g i) + total tail _ = (f i + total tail f) + (g i + total tail g)
    rw [ih]
    omega

/-- Correlation of two rows supported on slots e(i), i=0,...,57, with zero
elsewhere. w i j is the combined dot product of the two endpoint columns.
Allowing arbitrary weights makes the regrouping independent of the signs. -/
def lag (e : Nat → Nat) (k : Nat) (w : Nat → Nat → Int) : Int :=
  total (List.range 58) fun i =>
    total (List.range 58) fun j => if e j = e i + k then w i j else 0

theorem single_lag (k : Nat) (w : Nat → Nat → Int) :
    lag id k w = lag single (2*k) w := by
  unfold lag single
  congr 1
  funext i
  congr 1
  funext j
  simp only [id_eq]
  split <;> split <;> first | rfl | omega

theorem domino_even_lag (k : Nat) (w : Nat → Nat → Int) :
    lag id (2*k) w = lag domino (4*k) w := by
  unfold lag domino
  congr 1
  funext i
  congr 1
  funext j
  simp only [id_eq]
  split <;> split <;> first | rfl | omega

theorem domino_odd_lag (k : Nat) (w : Nat → Nat → Int) :
    lag id (2*k+1) w = lag domino (4*k+1) w + lag domino (4*k+3) w := by
  unfold lag domino
  rw [← total_add]
  congr 1
  funext i
  rw [← total_add]
  congr 1
  funext j
  simp only [id_eq]
  repeat' split
  all_goals first | omega | simp_all

/-- Cancellation in the spaced rows implies cancellation after compression. -/
theorem domino_descent (w : Nat → Nat → Int)
    (h : ∀ k, 0 < k → k < 116 → lag domino k w = 0)
    (k : Nat) (hk : 0 < k) (hn : k < 58) : lag id k w = 0 := by
  by_cases even : k % 2 = 0
  · have eq : k = 2 * (k/2) := by omega
    rw [eq, domino_even_lag]
    apply h <;> omega
  · have eq : k = 2 * (k/2) + 1 := by omega
    rw [eq, domino_odd_lag]
    rw [h _ (by omega) (by omega), h _ (by omega) (by omega)]
    rfl

/-- A translated selector and its mirror jointly cover each of the 116 slots
once. A support indicator u is extended by zero outside 0,...,115-d.
The sum u(i)+u(115-d-i) records membership in the folded lower slots. -/
def cover (d : Int) (u : Int → Int) := ∀ i, 0 ≤ i → i < 116 →
    u i + u (i-d) + u (115-i) + u (115-i-d) = 1

private theorem fold_unique (d : Int) (hd : 0 < d) (u : Int → Int)
    (outside : ∀ i, (i < 0 ∨ 115-d < i) → u i = 0)
    (covered : cover d u) (t : Int → Int)
    (base : ∀ i, i < 0 → t i = 0)
    (step : ∀ i, 0 ≤ i → i < 116 → t i + t (i-d) = 1)
    (j : Nat) (hj : j < 116) : u j + u (115-d-j) = t j := by
  induction j using Nat.strongRecOn with
  | ind j prev =>
    have h1 := covered j (by omega) (by omega)
    have h2 := step j (by omega) (by omega)
    by_cases h : (j : Int)-d < 0
    · have h3 := outside ((j : Int)-d) (Or.inl h)
      have h4 := outside (115-j) (Or.inr (by omega))
      have h5 := base ((j : Int)-d) h
      have he : 115-d-(j : Int) = 115-j-d := by omega
      rw [he]
      omega
    · let k := ((j : Int)-d).toNat
      have hk : (k : Int) = (j : Int)-d := by dsimp [k]; omega
      have h3 := prev k (by omega) (by omega)
      rw [hk] at h3
      have he : 115-d-((j : Int)-d) = 115-j := by omega
      have he' : 115-d-(j : Int) = 115-j-d := by omega
      rw [he] at h3
      rw [he']
      omega

theorem translate_lower_slots (d : Int) (hd : d = 1 ∨ d = 2) (u : Int → Int)
    (outside : ∀ i, (i < 0 ∨ 115-d < i) → u i = 0)
    (covered : cover d u) (j : Nat) (hj : j < 116) :
    u j + u (115-d-j) = if (j : Int) % (2*d) < d then 1 else 0 := by
  let t := fun i : Int => if 0 ≤ i ∧ i % (2*d) < d then (1 : Int) else 0
  have h := fold_unique d (by omega) u outside covered t
    (by intro i hi; simp [t, Int.not_le.mpr hi])
    (by intro i hi hn; unfold t; rcases hd with rfl | rfl <;>
        split <;> split <;> first | rfl | omega) j hj
  simpa [t] using h

#print axioms translate_lower_slots
#print axioms order_two_mod_29
#print axioms single_lag
#print axioms domino_descent
#print axioms domino_reflect
#print axioms single_reflect

end Length116
