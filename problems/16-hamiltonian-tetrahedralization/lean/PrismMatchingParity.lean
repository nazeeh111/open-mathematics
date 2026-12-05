import Std

namespace PrismMatchingParity

/-- Edge i joins index i to its cyclic successor. -/
def mark {m : Nat} (pos : 0<m) (row : Fin m → Bool) (i : Nat) : Bool :=
  row ⟨i%m,Nat.mod_lt _ pos⟩

private theorem periodic {m} (h : 0<m) (row : Fin m → Bool) (i : Nat) :
    mark h row (i+m) = mark h row i := by simp [mark]

/-- At the common vertex of edges i and i+1, equal support and disjoint
edge colors force a marked edge to be followed by the opposite color. -/
private theorem alternate (t b : Nat → Bool)
    (disjoint : ∀ i, ¬(t i = true ∧ b i = true))
    (same : ∀ i, (t i || t (i+1)) = (b i || b (i+1))) (i : Nat) :
    (t i = true → b (i+1) = true) ∧ (b i = true → t (i+1) = true) := by
  have d := disjoint i
  have eq := same i
  cases h : t i <;> cases k : b i <;> simp_all

private theorem incompatible {m : Nat} (odd : m%2=1) (t b : Nat → Bool)
    (perT : ∀ i, t (i+m)=t i) (perB : ∀ i, b (i+m)=b i)
    (disjoint : ∀ i, ¬(t i = true ∧ b i = true))
    (same : ∀ i, (t i || t (i+1)) = (b i || b (i+1)))
    (i : Nat) (used : t i = true ∨ b i = true) : False := by
  have step := alternate t b disjoint same
  have even (k : Nat) :
      (t i = true → t (i+2*k) = true) ∧ (b i = true → b (i+2*k) = true) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e : i+2*(k+1) = i+2*k+1+1 := by omega
      rw [e]
      exact ⟨fun h => (step _).2 ((step _).1 (ih.1 h)),
             fun h => (step _).1 ((step _).2 (ih.2 h))⟩
  have e : i+2*(m/2)+1 = i+m := by omega
  rcases used with h | h
  · have endColor := (step (i+2*(m/2))).1 ((even (m/2)).1 h)
    rw [e,perB] at endColor
    exact disjoint i ⟨h,endColor⟩
  · have endColor := (step (i+2*(m/2))).2 ((even (m/2)).2 h)
    rw [e,perT] at endColor
    exact disjoint i ⟨endColor,h⟩

/-- For a nonempty pair of edge-disjoint horizontal selections on an odd
cycle some vertex belongs to only one row's support. At index j+1 its two
incident edge labels are j and j+1, reduced modulo m. The statement even
holds without the separate assumption that each row is a matching. -/
theorem different_support {m : Nat} (pos : 0<m) (odd : m%2=1)
    (top bottom : Fin m → Bool) (disjoint : ∀ j, ¬(top j = true ∧ bottom j = true))
    (nonempty : ∃ i, top i = true ∨ bottom i = true) :
    ∃ j : Fin m,
      (top j || mark pos top (j.val+1)) ≠ (bottom j || mark pos bottom (j.val+1)) := by
  apply Classical.byContradiction
  intro notFound
  have same (j : Fin m) : (top j || mark pos top (j.val+1)) =
      (bottom j || mark pos bottom (j.val+1)) := by
    apply Classical.byContradiction
    intro ne
    exact notFound ⟨j,ne⟩
  have nextMod (i : Nat) : (i%m+1)%m = (i+1)%m := by simp [Nat.add_mod]
  have across (i : Nat) : (mark pos top i || mark pos top (i+1)) =
      (mark pos bottom i || mark pos bottom (i+1)) := by
    simpa only [mark,nextMod] using same ⟨i%m,Nat.mod_lt _ pos⟩
  obtain ⟨i,used⟩ := nonempty
  exact incompatible odd (mark pos top) (mark pos bottom) (periodic pos top)
    (periodic pos bottom) (fun j => disjoint ⟨j%m,Nat.mod_lt _ pos⟩) across i.val
    (by simpa [mark,Nat.mod_eq_of_lt i.isLt] using used)

#print axioms different_support
end PrismMatchingParity
