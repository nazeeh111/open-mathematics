import PolytopeGeometry

/-!
Consecutive positions in a finite sequence of nonempty lists.
The block lengths may differ, as required by mixed diagonal changes
and strict flips. The indexing uses exactly the sum of the lengths.
-/

noncomputable section
namespace PolytopeGeometry.MarkedFlip.Order

variable {k : ℕ} (d : Fin k → ℕ)

abbrev Index := Σ i, Fin (d i)

def lower (i : Fin k) := Finset.univ.filter (fun j => j < i)

def offset (i : Fin k) := ∑ j ∈ lower i, d j

private theorem add_le {i : Fin k} {s : Finset (Fin k)}
    (sub : insert i (lower i) ⊆ s) :
    offset d i + d i ≤ ∑ j ∈ s, d j := by
  rw [add_comm, offset, ← Finset.sum_insert (show i ∉ lower i by simp [lower])]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

theorem bound (i : Fin k) : offset d i + d i ≤ ∑ j, d j :=
  add_le d (Finset.subset_univ _)

theorem increasing {i j : Fin k} (h : i < j) : offset d i + d i ≤ offset d j := by
  apply add_le
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | lt
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp lt).2 h⟩

def position (x : Index d) : Fin (∑ i, d i) :=
  ⟨offset d x.1 + x.2.val, lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _) (bound d x.1)⟩

theorem position_injective : Function.Injective (position d) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have e := congrArg Fin.val h
  change offset d i + a.val = offset d j + b.val at e
  rcases lt_trichotomy i j with lt | eq | gt
  · have := increasing d lt
    omega
  · subst j
    have same : a = b := Fin.ext (by omega)
    rw [same]
  · have := increasing d gt
    omega

def enumerate : Index d ≃ Fin (∑ i, d i) :=
  Equiv.ofBijective (position d) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨position_injective d, by simp [Index, Fintype.card_sigma]⟩)

theorem first (positive : ∀ i, 0 < d i) (x : Index d) (start : (enumerate d x).val = 0) :
    x.1.val = 0 ∧ x.2.val = 0 := by
  change offset d x.1 + x.2.val = 0 at start
  by_cases h : x.1.val = 0
  · exact ⟨h,by omega⟩
  · let i : Fin k := ⟨0,by omega⟩
    have hi : i < x.1 := by change 0 < x.1.val; omega
    have := increasing d hi
    have := positive i
    omega

theorem last (positive : ∀ i, 0 < d i) (x : Index d)
    (finish : (enumerate d x).val + 1 = ∑ i, d i) :
    x.1.val + 1 = k ∧ x.2.val + 1 = d x.1 := by
  change offset d x.1 + x.2.val + 1 = ∑ i, d i at finish
  have := bound d x.1
  by_cases h : x.1.val + 1 = k
  · exact ⟨h,by omega⟩
  · let i : Fin k := ⟨x.1.val + 1, by omega⟩
    have hi : x.1 < i := by change x.1.val < x.1.val + 1; omega
    have := increasing d hi
    have := positive i
    have := bound d i
    omega

/-- Every step is internal to one list or goes from the end of a list
to the start of its immediate successor. -/
theorem consecutive (positive : ∀ i, 0 < d i) (x y : Index d)
    (step : (enumerate d x).val + 1 = (enumerate d y).val) :
    (∃ (i : Fin k) (a b : Fin (d i)), x = ⟨i,a⟩ ∧ y = ⟨i,b⟩ ∧ a.val + 1 = b.val) ∨
    (x.1.val + 1 = y.1.val ∧ x.2.val + 1 = d x.1 ∧ y.2.val = 0) := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  change offset d i + a.val + 1 = offset d j + b.val at step
  rcases lt_trichotomy i j with lt | eq | gt
  · right
    have le := increasing d lt
    have nextIndex : i.val + 1 = j.val := by
      by_contra ne
      let m : Fin k := ⟨i.val+1,by omega⟩
      have im : i < m := by change i.val < i.val + 1; omega
      have mj : m < j := by change i.val + 1 < j.val; omega
      have := increasing d im
      have := increasing d mj
      have := positive m
      omega
    exact ⟨nextIndex,by simp only; omega,by simp only; omega⟩
  · subst j
    exact Or.inl ⟨i,a,b,rfl,rfl,by omega⟩
  · have := increasing d gt
    omega

end PolytopeGeometry.MarkedFlip.Order
