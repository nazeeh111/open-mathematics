import BoundedOps

/-! Two bounded searches used by the compiler. The first inverts
a concatenation, and the second finds the first occurrence of a name. -/
namespace ThreeRows.Bounded
open Columns

theorem sums_eq (n : Nat) (u v : Nat → Nat)
    (h : ∀ i, i < n → u i = v i) : sums u n = sums v n :=
  Nat.le_antisymm (sums_mono n (fun i hi => Nat.le_of_eq (h i hi)))
    (sums_mono n (fun i hi => Nat.le_of_eq (h i hi).symm))

theorem flags (p : Nat → Prop) (n : Nat) (h : ∀ i, i < n → p i) :
    sums (fun i => flag (p i)) n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sums,ih (fun i hi => h i (by omega)),flag_one.mpr (h n (by omega))]

theorem locate_index (u : Nat → Nat) (n k : Nat) :
    sums (fun i => flag (¬ k < sums u i)) n - 1 = (locate u n k).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [locate]
    split
    · rename_i h
      rw [sums,flag_zero.mpr (show ¬ ¬ k < sums u n from fun ne => ne h),Nat.add_zero]
      exact ih
    · rename_i h
      rw [flags (fun i => ¬ k < sums u i) (n+1) (fun i hi a => h (Nat.lt_of_lt_of_le a (Columns.mono u (Nat.le_of_lt_succ hi))))]
      rfl

theorem locate_offset (u : Nat → Nat) (n k : Nat) :
    (if n = 0 then 0 else k - sums u (locate u n k).1) = (locate u n k).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [if_neg (by omega),locate]
    split
    · rename_i h
      have ne : n ≠ 0 := by rintro rfl; simp [sums] at h
      rwa [if_neg ne] at ih
    · rfl

theorem idx_seen (l : List Nat) (a k : Nat) (h : k < l.length) :
    (∃ j, j < k+1 ∧ l[j]? = some a) ↔ ¬ k < l.idxOf a := by
  induction l generalizing k with
  | nil => contradiction
  | cons b l ih =>
    by_cases eq : a = b
    · subst b
      exact iff_of_true ⟨0,by omega,rfl⟩ (by simp)
    have ne : (b == a) = false := by simp [Ne.symm eq]
    simp only [List.idxOf_cons,ne,cond_false]
    cases k with
    | zero =>
      simp only [Nat.zero_add,Nat.lt_one_iff,List.getElem?_cons_zero]
      simp [Ne.symm eq]
    | succ k =>
      rw [Nat.succ_lt_succ_iff,← ih k (by simpa using h)]
      constructor
      · rintro ⟨_|i,hi,e⟩
        · exact False.elim (eq (Option.some.inj e).symm)
        · exact ⟨i,by omega,e⟩
      · rintro ⟨i,hi,e⟩
        exact ⟨i+1,by omega,e⟩

theorem count_lt (m n : Nat) :
    sums (fun i => flag (i < m)) n = min m n := by
  induction n with
  | zero => simp [sums]
  | succ n ih =>
    rw [sums,ih]
    by_cases h : n < m
    · rw [flag_one.mpr h]; omega
    · rw [flag_zero.mpr h]; omega

theorem idx_sum (l : List Nat) (a : Nat) :
    sums (fun i => flag (¬ ∃ j, j < i+1 ∧ l[j]? = some a)) l.length = l.idxOf a := by
  refine (sums_eq _ _ (fun i => flag (i < l.idxOf a)) ?_).trans ?_
  · intro i h
    simp only [idx_seen l a i h,Decidable.not_not]
  · rw [count_lt]
    by_cases ha : a ∈ l
    · exact Nat.min_eq_left (Nat.le_of_lt (List.idxOf_lt_length ha))
    · rw [List.idxOf_eq_length ha,Nat.min_self]

variable {X : Type} {ρ : X → State} {n k : X → Nat} {f : X → Nat → Nat}

theorem Calc.skip {v : X × Nat → Nat} (h : Calc (under ρ) v) :
    Calc (under (under ρ)) (fun p => v (p.1.1,p.2)) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c.raiseAt 1,fun p => ?_⟩
  have d : Renamed (ρ p.1.1) (under ρ p.1) 0 :=
    ⟨rfl,fun i => by rw [show bump 0 i = i+1 by simp [bump]]; rfl⟩
  exact (c.weaken (d.push p.2)).trans (hc (p.1.1,p.2))

theorem Calc.locate (a : Calc ρ n) (d : Calc ρ k)
    (e : Calc (under ρ) (fun x => f x.1 x.2)) :
    Calc ρ (fun x => (Columns.locate (f x) (n x) (k x)).1) ∧
    Calc ρ (fun x => (Columns.locate (f x) (n x) (k x)).2) := by
  have step : Calc (under ρ) (fun x => sums (f x.1) x.2) :=
    (Calc.index ρ).sum (f := fun x => f x.1) e.skip
  have b : Calc ρ (fun x => (Columns.locate (f x) (n x) (k x)).1) := by
    have total := a.sum (f := fun x i => flag (¬ k x < sums (f x) i)) (d.up.lt step).not
    exact (total.sub (Calc.k ρ 1)).congr (fun x => locate_index _ _ _)
  refine ⟨b,?_⟩
  have c := b.sum (f := f) e
  exact ((a.eq (Calc.k ρ 0)).ite (Calc.k ρ 0) (d.sub c)).congr
    (fun x => locate_offset _ _ _)

end ThreeRows.Bounded
