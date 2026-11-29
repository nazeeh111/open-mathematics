import Std

namespace ConeBridge

variable {V I : Type}

/-- Exact vertex set of an edge or triangle, expressed without decidable equality. -/
def ExactlyTwo (P : V → Prop) : Prop :=
  ∃ a b, a ≠ b ∧ ∀ v, P v ↔ v = a ∨ v = b

def ExactlyThree (P : V → Prop) : Prop :=
  ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ∀ v, P v ↔ v = a ∨ v = b ∨ v = c

/-- Removing the apex from a presented triple when it is its first vertex. -/
private theorem remove_first {P : V → Prop} {apex b c : V}
    (fresh : ¬ P apex) (hb : apex ≠ b) (hc : apex ≠ c) (hbc : b ≠ c)
    (h : ∀ v, (v = apex ∨ P v) ↔ v = apex ∨ v = b ∨ v = c) :
    ExactlyTwo P := by
  refine ⟨b, c, hbc, fun v => ?_⟩
  by_cases hv : v = apex
  · subst v
    simp [fresh, hb, hc]
  · simpa [hv] using h v

theorem adjoin_fresh {P : V → Prop} {apex : V} (fresh : ¬ P apex) :
    ExactlyThree (fun v => v = apex ∨ P v) ↔ ExactlyTwo P := by
  constructor
  · rintro ⟨a, b, c, hab, hbc, hac, h⟩
    have ha := (h apex).mp (Or.inl rfl)
    rcases ha with rfl | rfl | rfl
    · exact remove_first fresh hab hac hbc h
    · apply remove_first fresh (Ne.symm hab) hbc hac
      intro v
      exact (h v).trans (by simp only [or_left_comm, or_comm, or_assoc])
    · apply remove_first fresh (Ne.symm hac) (Ne.symm hbc) hab
      intro v
      exact (h v).trans (by simp only [or_left_comm, or_comm, or_assoc])
  · rintro ⟨a, b, hab, h⟩
    have hna : apex ≠ a := fun e => fresh ((h apex).mpr (Or.inl e))
    have hnb : apex ≠ b := fun e => fresh ((h apex).mpr (Or.inr e))
    exact ⟨apex, a, b, hna, hab, hnb, fun v => or_congr_right (h v)⟩

/-- Cells are indexed by their base triangles. A vertex belongs to a cone cell
    when it is the apex or belongs to its base. -/
def cone (apex : V) (B : I → V → Prop) (i : I) (v : V) : Prop :=
  v = apex ∨ B i v

def Adjacent (card : (V → Prop) → Prop) (B : I → V → Prop) (i j : I) : Prop :=
  i ≠ j ∧ card (fun v => B i v ∧ B j v)

theorem cone_face_iff_base_edge {B : I → V → Prop} {apex : V}
    (outside : ∀ i, ¬ B i apex) (i j : I) :
    Adjacent ExactlyThree (cone apex B) i j ↔ Adjacent ExactlyTwo B i j := by
  have inter : (fun v => cone apex B i v ∧ cone apex B j v) =
      (fun v => v = apex ∨ (B i v ∧ B j v)) := by
    funext v
    apply propext
    simp only [cone]
    by_cases h : v = apex <;> simp [h]
  unfold Adjacent
  rw [inter, adjoin_fresh (fun h => outside i h.1)]

/-- The ordering covers all cells injectively and consecutively traverses edges. -/
def SpanningOrder {m : Nat} (order : Fin m → I) (edge : I → I → Prop) : Prop :=
  (∀ i j, order i = order j → i = j) ∧ (∀ j, ∃ i, order i = j) ∧
    ∀ i j, i.val + 1 = j.val → edge (order i) (order j)

theorem spanning_order_iff {m : Nat} {B : I → V → Prop} {apex : V}
    (outside : ∀ i, ¬ B i apex) (order : Fin m → I) :
    SpanningOrder order (Adjacent ExactlyThree (cone apex B)) ↔
    SpanningOrder order (Adjacent ExactlyTwo B) := by
  simp only [SpanningOrder, cone_face_iff_base_edge outside]

end ConeBridge

#print axioms ConeBridge.cone_face_iff_base_edge
#print axioms ConeBridge.spanning_order_iff
