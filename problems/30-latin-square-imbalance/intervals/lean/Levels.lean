import Shift

/-!
# The two adjustments of the distance in one pair of residues

'consecutive' selects P out of 2P ranks at an arbitrary prescribed
increase in rank sum. 'tune' combines this with a list of larger steps.
-/

namespace Balance.Insert
open Finset

lemma endCount {v m : ℕ} (h : v ≤ m) :
    (∑ i ∈ range m, if i < m-v then (0 : ℕ) else 1) = v := by
  have h₁ : (∑ i ∈ range m, if i < m-v then (1 : ℕ) else 0) = m-v := by
    have hf : (range m).filter (fun i => i < m-v) = range (m-v) := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [← sum_filter,hf]
    simp
  have h₂ : (∑ i ∈ range m, if i < m-v then (0 : ℕ) else 1) +
      (∑ i ∈ range m, if i < m-v then (1 : ℕ) else 0) = m := by
    rw [← sum_add_distrib]
    have E (i : ℕ) : (if i < m-v then (0 : ℕ) else 1) +
        (if i < m-v then (1 : ℕ) else 0) = 1 := by split <;> rfl
    simp_rw [E]
    simp
  omega

/-- Moving forward from the first m ranks covers all m²+1 sums.
    The output is strictly increasing, so no selected label is repeated. -/
theorem consecutive {m z : ℕ} (hm : 0 < m) (hz : z ≤ m*m) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i < m, i ≤ f i ∧ f i < 2*m) ∧
    (∑ i ∈ range m, f i) = (∑ i ∈ range m, i) + z := by
  let q := z/m
  let v := z%m
  have hv : v < m := Nat.mod_lt _ hm
  have e : v + m*q = z := Nat.mod_add_div z m
  have hq : q ≤ m := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_left h hm
    omega
  have g : q = m → v = 0 := by
    rintro rfl'
    rw [rfl'] at e
    omega
  let f (i : ℕ) := i+q+(if i < m-v then 0 else 1)
  refine ⟨f,?_,?_,?_⟩
  · intro i j hij
    unfold f
    split_ifs <;> omega
  · intro i hi
    constructor
    · exact (Nat.le_add_right i q).trans (Nat.le_add_right _ _)
    · unfold f
      split_ifs <;> omega
  · unfold f
    rw [sum_add_distrib,sum_add_distrib,endCount hv.le]
    simp only [sum_const,card_range,smul_eq_mul]
    omega

lemma cross {P : ℕ} (F : ℕ → ℤ) (t K : ℤ) (hK : 0 ≤ K)
    (h₀ : F 0 ≤ t) (hP : t ≤ F P)
    (step : ∀ i < P, F (i+1) - F i ≤ K) :
    ∃ i ≤ P, 0 ≤ F i-t ∧ F i-t ≤ K := by
  induction P with
  | zero => exact ⟨0,le_rfl,by omega⟩
  | succ n ih =>
    by_cases h : t ≤ F n
    · obtain ⟨i,hi,e⟩ := ih h (fun i a => step i (by omega))
      exact ⟨i,by omega,e⟩
    · have := step n (by omega)
      exact ⟨n+1,le_rfl,by omega⟩

/-- F includes the lower middle choice of rank sum. Its steps need
    no positive lower bound once the target is bracketed. -/
theorem tune {P : ℕ} (hP : 0 < P) (F : ℕ → ℤ) (t K : ℤ)
    (room : 0 ≤ K ∧ K ≤ ((P*P/2 : ℕ) : ℤ)) (start : F 0 ≤ t)
    (finish : t ≤ F P) (step : ∀ i < P, F (i+1)-F i ≤ K) :
    ∃ i ≤ P, ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ j < P, j ≤ f j ∧ f j < 2*P) ∧
      F i + ((∑ j ∈ range P, f j : ℕ) : ℤ) -
        ((∑ j ∈ range P, j : ℕ) : ℤ) - ((P*P/2 : ℕ) : ℤ) = t := by
  obtain ⟨i,hi,h,h'⟩ := cross F t K room.1 start finish step
  let z := (P*P/2) - (F i - t).toNat
  have le : z ≤ P*P := by unfold z; omega
  obtain ⟨f,hf,hb,hs⟩ := consecutive hP le
  refine ⟨i,hi,f,hf,hb,?_⟩
  rw [hs]
  unfold z
  omega

/-- Twice the sum of distances from one oriented pair of arithmetic
    progressions with fixed sign. The means are doubled. -/
def term (K q m m' w w' : ℤ) :=
  (K-q)*(m-m'-q*(w+w'))

/-- The two carries are equal or differ by one. In both cases the two
    slopes inside each block have opposite signs. -/
theorem slope (K q m₀ m₁ n₀ n₁ w z c d : ℤ) :
    term K (q+1+c) m₀ n₀ w z + term K (q+1+d) m₁ n₁ (-w) (-z) -
    (term K (q+c) m₀ n₀ w z + term K (q+d) m₁ n₁ (-w) (-z)) =
    -(m₀+m₁-n₀-n₁)+2*(c-d)*(w+z) := by
  unfold term
  ring

/-- The extra site counts annul both slopes at once. -/
theorem cancel (a b u p : ℤ) :
    u - 2*p*(b-a) + (2*p*b+max 0 (-u)) - (2*p*a+max 0 u) = 0 := by
  have h : u + max 0 (-u) = max 0 u := by omega
  linarith

end Balance.Insert
