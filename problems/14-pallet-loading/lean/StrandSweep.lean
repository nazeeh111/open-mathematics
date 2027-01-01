import StrandCuts

/-!
Coordinates i,j enumerate the two lists in loop order (the second list
is reversed). m,w are their sizes. k = 0,..,n is time from one end.
The recurrence is defined on natural indices, but the graph and its minimality
are explicitly restricted to the finite rectangle, which may be empty.
-/

namespace PalletLoading.Strands

abbrev Calendar := ℕ → ℕ → Option ℤ
abbrev Table := ℕ → ℕ → ℕ
abbrev Bits := ℕ → ℕ → ℕ → Prop

def fills (t : Table) : Bits := fun i j k => k < t i j

def Bounded (m w n : ℕ) (t : Table) : Prop :=
  ∀ i j, i < m → j < w → t i j ≤ n+1

def Covers (m w n : ℕ) (s f : Bits) : Prop :=
  ∀ i j k, i < m → j < w → k ≤ n → s i j k → f i j k

structure Valid (m w n : ℕ) (p : ℤ) (c : Calendar) (f : Bits) : Prop where
  stepI : ∀ i j k, i+1 < m → j < w → k ≤ n →
    f i j k → f (i+1) j k
  stepJ : ∀ i j k, i < m → j+1 < w → k ≤ n →
    f i j k → f i (j+1) k
  hold : ∀ i j k, i < m → j < w → k < n → ¬cut p (c i j) (k+1) →
    (f i j k ↔ f i j (k+1))

inductive Reach (m w n : ℕ) (p : ℤ) (c : Calendar) (s : Bits) : Bits where
  | start {i j k} : i < m → j < w → k ≤ n → s i j k → Reach m w n p c s i j k
  | stepI {i j k} : i+1 < m → Reach m w n p c s i j k → Reach m w n p c s (i+1) j k
  | stepJ {i j k} : j+1 < w → Reach m w n p c s i j k → Reach m w n p c s i (j+1) k
  | next {i j k} : k < n → ¬cut p (c i j) (k+1) →
      Reach m w n p c s i j k → Reach m w n p c s i j (k+1)
  | prev {i j k} : ¬cut p (c i j) (k+1) →
      Reach m w n p c s i j (k+1) → Reach m w n p c s i j k

variable {m w n i j k : ℕ} {p : ℤ} {c : Calendar} {s f : Bits} {t : Table}

theorem Reach.valid : Valid m w n p c (Reach m w n p c s) where
  stepI _ _ _ hi _ _ h := .stepI hi h
  stepJ _ _ _ _ hj _ h := .stepJ hj h
  hold _ _ _ _ _ hk hc := ⟨.next hk hc, .prev hc⟩

theorem Reach.covers : Covers m w n s (Reach m w n p c s) :=
  fun _ _ _ hi hj hk hs => .start hi hj hk hs

theorem Reach.bounds (hr : Reach m w n p c s i j k) : i < m ∧ j < w ∧ k ≤ n := by
  induction hr <;> omega

theorem Reach.forced (hf : Valid m w n p c f) (hs : Covers m w n s f)
    (hr : Reach m w n p c s i j k) : f i j k := by
  induction hr with
  | start hi hj hk h => exact hs _ _ _ hi hj hk h
  | stepI hi h ih => exact hf.stepI _ _ _ hi h.bounds.2.1 h.bounds.2.2 ih
  | stepJ hj h ih => exact hf.stepJ _ _ _ h.bounds.1 hj h.bounds.2.2 ih
  | next hk hc h ih => exact (hf.hold _ _ _ h.bounds.1 h.bounds.2.1 hk hc).mp ih
  | prev hc h ih =>
    obtain ⟨hi,hj,hk⟩ := h.bounds
    exact (hf.hold _ _ _ hi hj (by omega) hc).mpr ih

/-- The two table lookups are at earlier positions in the stated loop order.
    A missing predecessor contributes zero. -/
def sweep (n : ℕ) (p : ℤ) (c : Calendar) (t : Table) (i j : ℕ) : ℕ :=
  stretch n p (c i j) (max (t i j) (max
    (if i = 0 then 0 else sweep n p c t (i-1) j)
    (if j = 0 then 0 else sweep n p c t i (j-1))))
termination_by i+j
decreasing_by all_goals omega

def raw (t out : Table) (i j : ℕ) : ℕ :=
  max (t i j) (max (if i = 0 then 0 else out (i-1) j)
                   (if j = 0 then 0 else out i (j-1)))

theorem sweep_eq (n : ℕ) (p : ℤ) (c : Calendar) (t : Table) (i j : ℕ) :
    sweep n p c t i j = stretch n p (c i j) (raw t (sweep n p c t) i j) := by
  rw [sweep]
  rfl

theorem sweep_le (n : ℕ) (p : ℤ) (c : Calendar) (t : Table) (i j : ℕ) :
    sweep n p c t i j ≤ n+1 := by
  rw [sweep_eq]
  exact stretch_le _ _ _ _

theorem raw_le_sweep (p : ℤ) (c : Calendar) (ht : Bounded m w n t)
    (hi : i < m) (hj : j < w) :
    raw t (sweep n p c t) i j ≤ sweep n p c t i j := by
  conv => rhs; rw [sweep_eq]
  apply le_stretch
  have h0 := ht i j hi hj
  have h1 := sweep_le n p c t (i-1) j
  have h2 := sweep_le n p c t i (j-1)
  unfold raw
  split_ifs <;> omega

theorem sweep_covers (p : ℤ) (c : Calendar) (ht : Bounded m w n t) :
    Covers m w n (fills t) (fills (sweep n p c t)) := by
  intro i j k hi hj _ h
  exact lt_of_lt_of_le h (le_trans (le_max_left _ _) (raw_le_sweep p c ht hi hj))

theorem sweep_valid (c : Calendar) (hp : 0 < p) (ht : Bounded m w n t) :
    Valid m w n p c (fills (sweep n p c t)) where
  stepI i j k hi hj _ h := by
    have hs := raw_le_sweep p c ht hi hj
    simp only [raw, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at hs
    unfold fills at *
    omega
  stepJ i j k hi hj _ h := by
    have hs := raw_le_sweep p c ht hi hj
    simp only [raw, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at hs
    unfold fills at *
    omega
  hold i j k _ _ hk hc := by
    unfold fills
    rw [sweep_eq n p c t i j]
    constructor
    · intro h
      by_contra hn
      have he : stretch n p (c i j) (raw t (sweep n p c t) i j) = k+1 := by omega
      have hb := stretch_boundary hp (show 0 < stretch n p (c i j)
        (raw t (sweep n p c t) i j) by omega) (by omega)
      exact hc (he ▸ hb)
    · omega

/-- On a single strand, every column of the stretched prefix is forced by
    the raw prefix. No eligible cut is crossed. -/
theorem Valid.stretch_forced {h : ℕ} (hp : 0 < p) (hf : Valid m w n p c f)
    (hi : i < m) (hj : j < w) (base : ∀ k, k < h → f i j k) :
    ∀ k, k < stretch n p (c i j) h → f i j k := by
  intro k
  induction k with
  | zero =>
    intro hk
    apply base
    by_contra hn
    have he : h = 0 := by omega
    simp [he, stretch] at hk
  | succ k ih =>
    intro hk
    by_cases hh : k+1 < h
    · exact base _ hh
    · have hb := stretch_le n p (c i j) h
      exact (hf.hold i j k hi hj (by omega)
        (stretch_open hp (by omega : h ≤ k+1) hk)).mp (ih (by omega))

theorem sweep_forced (hp : 0 < p) (ht : Bounded m w n t)
    (hf : Valid m w n p c f) (hs : Covers m w n (fills t) f) :
    Covers m w n (fills (sweep n p c t)) f := by
  intro i j
  suffices aux : ∀ a b, a < m → b < w →
      ∀ k, k < sweep n p c t a b → f a b k from
    fun k hi hj _ h => aux i j hi hj k h
  intro a b
  induction e : a+b using Nat.strong_induction_on generalizing a b with
  | h r ih =>
    intro ha hb
    rw [sweep_eq n p c t a b]
    apply hf.stretch_forced hp ha hb
    intro k h
    unfold raw at h
    rcases lt_max_iff.mp h with h0|h12
    · have ht0 := ht a b ha hb
      exact hs _ _ _ ha hb (by omega) h0
    rcases lt_max_iff.mp h12 with h1|h2
    · cases a with
      | zero => simp at h1
      | succ a =>
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at h1
        have hx := sweep_le n p c t a b
        exact hf.stepI a b k ha hb (by omega)
          (ih (a+b) (by omega) a b rfl (by omega) hb k h1)
    · cases b with
      | zero => simp at h2
      | succ b =>
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at h2
        have hx := sweep_le n p c t a b
        exact hf.stepJ a b k ha hb (by omega)
          (ih (a+b) (by omega) a b rfl ha (by omega) k h2)

/-- Exact reachability from an arbitrary table of initial prefixes. -/
theorem sweep_iff (hp : 0 < p) (ht : Bounded m w n t)
    (hi : i < m) (hj : j < w) (hk : k ≤ n) :
    k < sweep n p c t i j ↔ Reach m w n p c (fills t) i j k :=
  ⟨sweep_forced hp ht Reach.valid Reach.covers _ _ _ hi hj hk,
   Reach.forced (sweep_valid c hp ht) (sweep_covers p c ht)⟩

end PalletLoading.Strands
