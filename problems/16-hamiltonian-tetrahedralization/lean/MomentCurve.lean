import Std

namespace MomentCurve

/-- With m+3 vertices indexed 0,...,m+2 the tetrahedron with index i
    has the four vertices 0,i+1,i+2,m+2. Here 0 ≤ i < m. -/
def HasVertex {m : Nat} (i : Fin m) (v : Nat) : Prop :=
  v = 0 ∨ v = i.val + 1 ∨ v = i.val + 2 ∨ v = m + 2

/-- Three distinct common vertices of two distinct maximal simplices. -/
def SharesFace {m : Nat} (i j : Fin m) : Prop :=
  i ≠ j ∧ ∃ a b c : Nat, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    HasVertex i a ∧ HasVertex j a ∧ HasVertex i b ∧ HasVertex j b ∧
    HasVertex i c ∧ HasVertex j c

theorem four_distinct {m : Nat} (i : Fin m) :
    0 < i.val + 1 ∧ i.val + 1 < i.val + 2 ∧ i.val + 2 < m + 2 := by
  have := i.isLt
  omega

private theorem middle_of_common {m : Nat} {i j : Fin m} {x : Nat}
    (hi : HasVertex i x) (hj : HasVertex j x) (h0 : x ≠ 0) (he : x ≠ m + 2)
    (hne : i ≠ j) : i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  simp only [HasVertex] at hi hj
  omega

private theorem next_face {m : Nat} {i j : Fin m} (h : i.val + 1 = j.val) :
    SharesFace i j := by
  have hi := i.isLt
  have hj := j.isLt
  refine ⟨?_, 0, i.val + 2, m + 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    subst j
    omega
  · omega
  · omega
  · omega
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem face_iff_consecutive {m : Nat} (i j : Fin m) :
    SharesFace i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  constructor
  · rintro ⟨hne, a, b, c, hab, hac, hbc, hai, haj, hbi, hbj, hci, hcj⟩
    have h : (a ≠ 0 ∧ a ≠ m + 2) ∨ (b ≠ 0 ∧ b ≠ m + 2) ∨
        (c ≠ 0 ∧ c ≠ m + 2) := by omega
    rcases h with ⟨ha, he⟩ | ⟨hb, he⟩ | ⟨hc, he⟩
    · exact middle_of_common hai haj ha he hne
    · exact middle_of_common hbi hbj hb he hne
    · exact middle_of_common hci hcj hc he hne
  · rintro (h | h)
    · exact next_face h
    · obtain ⟨hne, a, b, c, hab, hac, hbc, haj, hai, hbj, hbi, hcj, hci⟩ :=
        next_face h
      exact ⟨Ne.symm hne, a, b, c, hab, hac, hbc, hai, haj, hbi, hbj, hci, hcj⟩

/-- A permutation listing the graph's vertices with an edge at every step. -/
def HasHamiltonianPath {m : Nat} (Edge : Fin m → Fin m → Prop) : Prop :=
  ∃ order : Fin m → Fin m,
    (∀ i j, order i = order j → i = j) ∧ (∀ j, ∃ i, order i = j) ∧
    ∀ i j, i.val + 1 = j.val → Edge (order i) (order j)

theorem dual_path (m : Nat) : HasHamiltonianPath (@SharesFace m) := by
  exact ⟨id, fun _ _ e => e, fun j => ⟨j, rfl⟩,
    fun i j h => (face_iff_consecutive i j).2 (Or.inl h)⟩

/-- Value on (x,x²,x³) of the monic plane functional through the
    moment-curve points with parameters a,b,c. -/
def cubic (a b c x : Int) : Int := (x - a) * (x - b) * (x - c)

/-- The nonpositive side contains every sampled vertex exactly for a
    consecutive pair of roots and the rightmost sample as the third root. -/
theorem supporting_triples {N a b c : Int} (ha : 0 < a)
    (hab : a < b) (hbc : b < c) (hc : c ≤ N) :
    (∀ x : Int, 0 ≤ x → x ≤ N → cubic a b c x ≤ 0) ↔
       b = a + 1 ∧ c = N := by
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction
      intro gap
      have hpos : 0 < cubic a b c (a + 1) :=
        Int.mul_pos_of_neg_of_neg
          (Int.mul_neg_of_pos_of_neg (by omega) (by omega)) (by omega)
      have := h (a + 1) (by omega) (by omega)
      omega
    · apply Classical.byContradiction
      intro gap
      have hpos : 0 < cubic a b c N :=
        Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
      have := h N (by omega) (by omega)
      omega
  · rintro ⟨rfl, rfl⟩ x _ hx
    apply Int.mul_nonpos_of_nonneg_of_nonpos _ (by omega)
    by_cases h : x ≤ a
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)

end MomentCurve

#print axioms MomentCurve.supporting_triples
#print axioms MomentCurve.four_distinct
#print axioms MomentCurve.face_iff_consecutive
#print axioms MomentCurve.dual_path
