import Std

/-!
Finite support argument at length nine, after the two-row and
three-row coefficient comparisons in the systematic generator.
Arithmetic entries are represented by residues modulo five.
-/
namespace AJT.Joining

abbrev Entry := Fin 5
abbrev Row := Fin 6

def hits (x : Row → Entry) : Prop := ∃ i, x i ≠ 0

def mass (x : Row → Entry) : Nat :=
  (x 0).val + (x 1).val + (x 2).val +
    (x 3).val + (x 4).val + (x 5).val

def goodSum (x : Row → Entry) : Prop := mass x % 5 = 1

theorem hit (x : Row → Entry) (h : goodSum x) : hits x := by
  apply Classical.byContradiction
  intro nh
  have allzero (i : Row) : x i = 0 := Classical.byContradiction fun hx => nh ⟨i,hx⟩
  simp [goodSum, mass, allzero] at h

theorem coefficient : ∀ a b c : Fin 5, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    (1 + a) * b * c = 0 → a = 4 := by
  decide +kernel

def isolated (x y z : Row → Entry) : Prop :=
  ∀ i, x i ≠ 0 → y i = 0 ∧ z i = 0

def mixed (x y z : Row → Entry) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    y i = 0 → z i = 0 → z j = 0 → x j = 0 → x k = 0 → y k = 0 →
      (1 + x i) * y j * z k = 0

theorem entries (x y z : Row → Entry)
    (hy : hits y) (hz : hits z)
    (ix : isolated x y z) (iy : isolated y z x) (iz : isolated z x y)
    (h : mixed x y z) (i : Row) : x i = 0 ∨ x i = 4 := by
  by_cases hx : x i = 0
  · exact Or.inl hx
  right
  obtain ⟨j, hj⟩ := hy
  obtain ⟨k, hk⟩ := hz
  have hi0 := ix i hx
  have hj0 := iy j hj
  have hk0 := iz k hk
  have ij : i ≠ j := fun e => hj (e ▸ hi0.1)
  have jk : j ≠ k := fun e => hk (e ▸ hj0.1)
  have ik : i ≠ k := fun e => hk (e ▸ hi0.2)
  exact coefficient (x i) (y j) (z k) hx hj hk
    (h i j k ij jk ik hi0.1 hi0.2 hj0.1 hj0.2 hk0.1 hk0.2)

theorem massBound (x : Row → Entry) (hx : goodSum x)
    (h : ∀ i, x i = 0 ∨ x i = 4) : 16 ≤ mass x := by
  have d (i : Row) : (x i).val % 4 = 0 := by
    rcases h i with q|q <;> rw [q] <;> decide
  have d0 := d 0
  have d1 := d 1
  have d2 := d 2
  have d3 := d 3
  have d4 := d 4
  have d5 := d 5
  unfold goodSum at hx
  unfold mass at hx ⊢
  omega

/-- Every pair of rows misses a common extra column, and after
selecting one row on each of the three columns the mixed
coefficients vanish. These conditions are inconsistent. -/
theorem nineRows (x y z : Row → Entry)
    (sx : goodSum x) (sy : goodSum y) (sz : goodSum z)
    (pair : ∀ i j, (x i = 0 ∧ x j = 0) ∨ (y i = 0 ∧ y j = 0) ∨ (z i = 0 ∧ z j = 0))
    (tx : mixed x y z) (ty : mixed y z x) : False := by
  have hx := hit x sx
  have hy := hit y sy
  have hz := hit z sz
  have ix : isolated x y z := by
    obtain ⟨j,hj⟩ := hy
    obtain ⟨k,hk⟩ := hz
    intro i hi
    exact ⟨((pair i k).resolve_left (fun a => hi a.1) |>.resolve_right
      (fun a => hk a.2)).1, ((pair i j).resolve_left (fun a => hi a.1) |>.resolve_left
      (fun a => hj a.2)).1⟩
  have iy : isolated y z x := by
    obtain ⟨j,hj⟩ := hx
    intro i hi
    refine ⟨?_, Classical.byContradiction (fun h => hi (ix i h).1)⟩
    exact (((pair i j).resolve_left (fun a => hj a.2)).resolve_left (fun a => hi a.1)).1
  have iz : isolated z x y := by
    intro i hi
    exact ⟨Classical.byContradiction (fun h => hi (ix i h).2),
      Classical.byContradiction (fun h => hi (iy i h).1)⟩
  have mx := massBound x sx (entries x y z hy hz ix iy iz tx)
  have my := massBound y sy (entries y z x hz hx iy iz ix ty)
  have bound (i : Row) : (x i).val + (y i).val ≤ 4 := by
    by_cases h : x i = 0
    · rw [h]
      omega
    rw [(ix i h).1]
    omega
  have b0 := bound 0
  have b1 := bound 1
  have b2 := bound 2
  have b3 := bound 3
  have b4 := bound 4
  have b5 := bound 5
  unfold mass at mx my
  omega

#print axioms hit
#print axioms coefficient
#print axioms entries
#print axioms massBound
#print axioms nineRows
end AJT.Joining
