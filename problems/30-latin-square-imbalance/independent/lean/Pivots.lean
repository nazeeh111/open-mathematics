import Balance

/-! The integer triangular system underlying the assignment of independent shifts.
At time i the two available variables are indexed by false and true.
A missing variable can be set to zero since its column has zero coefficients.
A row outside S does not impose a constraint on the two new variables. -/

namespace Balance.Pivots
open Finset

abbrev Stream := ℕ → Bool → ℤ
abbrev Array2 := ℕ → ℕ → ℤ

def past (A B : Array2) (x : Stream) (i : ℕ) : ℤ :=
  ∑ j ∈ range i, (A i j * x j false + B i j * x j true)

def solves (S : Finset ℕ) (A B : Array2) (b : ℕ → ℤ) (x : Stream) (n : ℕ) : Prop :=
  ∀ i < n, i ∈ S → x i false + x i true = past A B x i + b i

/-- At each time one coordinate can be fixed before solving. -/
theorem forward (S : Finset ℕ) (A B : Array2) (b g f : ℕ → ℤ) (c : ℕ → Bool)
    (n : ℕ) : ∃ x : Stream, (∀ i < n, x i (c i) = f i) ∧
    ∀ i < n, x i false + x i true = if i ∈ S then past A B x i + b i else g i := by
  induction n with
  | zero => exact ⟨fun _ _ => 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx, he⟩ := ih
    let total := if n ∈ S then past A B x n + b n else g n
    let y : Stream := fun i u => if i = n then
      (if u = c i then f i else total - f i) else x i u
    have old (i : ℕ) (hi : i < n) (u : Bool) : y i u = x i u := by
      simp [y, hi.ne]
    have hp (i : ℕ) (hi : i ≤ n) : past A B y i = past A B x i := by
      apply sum_congr rfl
      intro j hj
      have hjn : j < n := lt_of_lt_of_le (mem_range.mp hj) hi
      rw [old j hjn, old j hjn]
    refine ⟨y, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
      · rw [old i h, hx i h]
      · subst i; simp [y]
    · intro i hi
      rw [hp i (Nat.le_of_lt_succ hi)]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
      · rw [old i h, old i h, he i h]
      · subst i
        change y n false + y n true = total
        cases hc : c n <;> simp [y, hc]

theorem integral (S : Finset ℕ) (A B : Array2) (b : ℕ → ℤ) (n : ℕ) :
    ∃ x : Stream, solves S A B b x n := by
  obtain ⟨x, _, he⟩ := forward S A B b 0 0 (fun _ => false) n
  exact ⟨x, fun i hi hs => (he i hi).trans (if_pos hs)⟩

theorem distinct_times (S : Finset ℕ) (A B : Array2) (b : ℕ → ℤ) (n i j : ℕ)
    (hi : i < n) (hj : j < n) (hne : i ≠ j) (u v : Bool) (a d : ℤ) :
    ∃ x : Stream, solves S A B b x n ∧ x i u = a ∧ x j v = d := by
  let c := fun k : ℕ => if k = i then u else v
  let f := fun k : ℕ => if k = i then a else d
  obtain ⟨x, hx, he⟩ := forward S A B b 0 f c n
  exact ⟨x, fun k hk hs => (he k hk).trans (if_pos hs),
    by simpa [c, f] using hx i hi, by simpa [c, f, hne.symm] using hx j hj⟩

theorem free_pair (S : Finset ℕ) (A B : Array2) (n i : ℕ)
    (hi : i < n) (hs : i ∉ S) (a d : ℤ) :
    ∃ x : Stream, solves S A B 0 x n ∧ x i false = a ∧ x i true = d := by
  obtain ⟨x, hx, he⟩ := forward S A B 0 (fun _ => a+d) (fun _ => a) (fun _ => false) n
  refine ⟨x, fun k hk h => (he k hk).trans (if_pos h), hx i hi, ?_⟩
  have ht := he i hi
  rw [if_neg hs, hx i hi] at ht
  omega

/-- For a prescribed row both entries of its leading pair can still be chosen
in the homogeneous system, using the difference of the preceding two columns. -/
theorem adjacent_pair (S : Finset ℕ) (A B : Array2) (n i : ℕ)
    (hi : i+1 < n) (hs : i+1 ∈ S) (hu : A (i+1) i - B (i+1) i = -1)
    (a d : ℤ) :
    ∃ x : Stream, solves S A B 0 x n ∧ x (i+1) false = a ∧ x (i+1) true = d := by
  let f : ℕ → ℤ := fun j => if j = i then -(a+d) else if j = i+1 then a else 0
  obtain ⟨x, hx, he⟩ := forward S A B 0 0 f (fun _ => false) n
  have hz (j : ℕ) (hj : j < i) : x j false = 0 ∧ x j true = 0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have h0 : past A B x j = 0 := by
        apply sum_eq_zero
        intro k hk
        have hp := mem_range.mp hk
        obtain ⟨h1, h2⟩ := ih k hp (by omega)
        simp [h1, h2]
      have hf : x j false = 0 := by
        rw [hx j (by omega)]
        simp [f, hj.ne, show j ≠ i+1 by omega]
      have ht := he j (by omega)
      simp [hf, h0] at ht
      exact ⟨hf, ht⟩
  have hp (k : ℕ) : (∑ j ∈ range i, (A k j * x j false + B k j * x j true)) = 0 := by
    apply sum_eq_zero
    intro j hj
    obtain ⟨h1, h2⟩ := hz j (mem_range.mp hj)
    simp [h1, h2]
  have hl : x i false = -(a+d) := by rw [hx i (by omega)]; simp [f]
  have hr : x i true = a+d := by
    have ht := he i (by omega)
    simp [past, hp, hl] at ht
    omega
  have ha : x (i+1) false = a := by rw [hx (i+1) hi]; simp [f]
  refine ⟨x, fun k hk h => (he k hk).trans (if_pos h), ha, ?_⟩
  have ht := he (i+1) hi
  simp [hs, ha, past, sum_range_succ, hp, hl, hr] at ht
  linarith [congrArg (fun z : ℤ => z*(a+d)) hu]

end Balance.Pivots
