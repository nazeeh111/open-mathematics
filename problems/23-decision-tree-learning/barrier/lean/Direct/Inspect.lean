import Direct.Cyclic
import Direct.DenseBits

/-! Read a cyclic word up to its first excessive fraction of zeros.
The last read is charged even when that bit first violates the test. -/

open Finset Direct.Slots UniformBarrier
open scoped Classical
noncomputable section

namespace Direct.Windows

variable {m : ℕ}

def row (i : Side m) : Finset (Pos m) := univ.image fun j => (i,j)
@[simp] theorem in_row {p : Pos m} {i : Side m} : p ∈ row i ↔ p.1 = i := by
  simp [row,Prod.ext_iff,eq_comm]

@[simp] theorem size_row (i : Side m) : (row i).card = m+m := by
  unfold row
  rw [card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)]
  simp [Side]

variable [NeZero (m+m)]
theorem arc_row (p : Pos m) (h : ℕ) : arc p h ⊆ row p.1 := by
  intro z hz
  obtain ⟨_,_,rfl⟩ := mem_image.mp hz
  exact in_row.mpr rfl

theorem arc_full (p : Pos m) : arc p (m+m) = row p.1 :=
  eq_of_subset_of_card_le (arc_row _ _) (by rw [size_row,arc_size _ le_rfl])

def stop (x : Input (Pos m)) (p : Pos m) (h : ℕ) : Prop :=
  h = m+m ∨ h < 64*(holes x (arc p h)).card

theorem stops (x : Input (Pos m)) (p : Pos m) : ∃ h, stop x p h :=
  ⟨m+m,Or.inl rfl⟩

def reach (x : Input (Pos m)) (p : Pos m) := Nat.find (stops x p)
def seen (x : Input (Pos m)) (p : Pos m) := arc p (reach x p)
def High (x : Input (Pos m)) (p : Pos m) :=
  64*(holes x (seen x p)).card ≤ reach x p

theorem limit (x : Input (Pos m)) (p : Pos m) : reach x p ≤ m+m :=
  Nat.find_min' (stops x p) (Or.inl rfl)

theorem length_eq (x : Input (Pos m)) (p : Pos m) : (seen x p).card = reach x p :=
  arc_size _ (limit x p)

theorem reach_pos (x : Input (Pos m)) (p : Pos m) : 0 < reach x p := by
  have s := Nat.find_spec (stops x p)
  change stop x p (reach x p) at s
  have ne : m+m ≠ 0 := NeZero.ne _
  by_contra! nonpos
  rw [Nat.eq_zero_of_le_zero nonpos] at s
  simp [stop,arc,holes,Ne.symm ne] at s

theorem high_few {x : Input (Pos m)} {p : Pos m} (high : High x p) :
    64*(holes x (row p.1)).card ≤ m+m := by
  have s : stop x p (reach x p) := Nat.find_spec (stops x p)
  have e := s.resolve_right (not_lt_of_ge high)
  unfold High seen at high
  rwa [e,arc_full] at high

/-- All but possibly the last read have passed the density test. -/
theorem spent (x : Input (Pos m)) (p : Pos m) :
    64*(holes x (seen x p)).card ≤ reach x p + 64 := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (reach_pos x p).ne'
  have prev : ¬stop x p k := Nat.find_min (stops x p) (show k < reach x p by omega)
  have bound : 64*(holes x (arc p k)).card ≤ k :=
    le_of_not_gt (fun h => prev (.inr h))
  have one : (holes x (seen x p)).card ≤ (holes x (arc p k)).card + 1 := by
    unfold seen
    rw [eq]
    unfold arc
    rw [range_add_one, image_insert]
    unfold holes
    rw [filter_insert]
    split
    · exact card_insert_le _ _
    exact Nat.le_add_right _ _
  omega

theorem inspect_same {x y : Input (Pos m)} {p : Pos m} (eq : Agrees (seen x p) y x) :
    reach y p = reach x p ∧ (High y p ↔ High x p) := by
  have stable : ∀ h ≤ reach x p, stop y p h ↔ stop x p h := by
    intro h hh
    have e : holes y (arc p h) = holes x (arc p h) :=
      holes_agree (fun i hi => eq i (arc_mono p hh hi))
    simp only [stop,e]
  have le : reach y p ≤ reach x p :=
    Nat.find_min' (stops y p) ((stable _ le_rfl).mpr (Nat.find_spec (stops x p)))
  have ge : reach x p ≤ reach y p :=
    Nat.find_min' (stops x p) ((stable _ le).mp (Nat.find_spec (stops y p)))
  have e := le_antisymm le ge
  have ev : seen y p = seen x p := by rw [seen,e,seen]
  exact ⟨e,by unfold High; rw [ev,holes_agree eq,e]⟩

def starts (x : Input (Pos m)) (i : Side m) :=
  univ.filter (fun j : Side m => High x (i,j))

theorem robust_margin {x : Input (Pos m)} {i : Side m}
    (few : 384*(holes x (row i)).card < m+m) :
    m < (starts x i).card := by
  let B := (row i).filter (fun p => ¬High x p)
  have sub : B ⊆ B.biUnion (seen x) :=
    fun p hp => mem_biUnion.mpr ⟨p,hp,arc_first _ (reach_pos x p)⟩
  obtain ⟨D,small,sep,bound⟩ := pack B (reach x)
  have count : ∑ p ∈ D, reach x p ≤ 64*(holes x (row i)).card := by
    have part : (D : Set (Pos m)).PairwiseDisjoint (fun p => holes x (seen x p)) := by
      intro a ha b hb ne
      exact (sep ha hb ne).mono (filter_subset _ _) (filter_subset _ _)
    have piece : (D.biUnion (seen x)) ⊆ row i := by
      intro z hz
      obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
      have e := in_row.mp (mem_filter.mp (small hp)).1
      exact e ▸ arc_row p _ hz
    have comp := card_le_card (holes_sub (x := x) piece)
    rw [holes_many,card_biUnion part] at comp
    refine le_trans ?_ (Nat.mul_le_mul_left _ comp)
    rw [Finset.mul_sum]
    exact sum_le_sum fun p hp => le_of_lt (lt_of_not_ge (mem_filter.mp (small hp)).2)
  have b : B.card ≤ 3 * ∑ p ∈ D, reach x p := (card_le_card sub).trans bound
  have sum : (starts x i).card + B.card = m+m := by
    have both := filter_card_add_filter_neg_card_eq_card (s := row i) (High x)
    rw [size_row] at both
    unfold B
    refine Eq.trans (congrArg (fun a => a + _) ?_) both
    unfold starts row
    rw [filter_image,card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)]
  omega

theorem robust {x : Input (Pos m)} {i : Side m}
    (few : 1024*(holes x (row i)).card < m+m) :
    m < (starts x i).card :=
  robust_margin (by omega)

end Direct.Windows
