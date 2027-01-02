import Direct.SectionSkipSwitch

/-!
# Recording a pivotal slot

A changing raw edge gives two different logical outputs. A changing
edge on the logical cube preserves the answers of every slot that
agrees at the two endpoints. We therefore only have to prescribe the
neighbors of its pivot. The projection onto the active words is the
identity on the padded cube, which directly preserves the count.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Section.Skip
open Repetition.Cut Repetition.Prune Repetition.Pivot

variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype J]
    {B : J → Finset I} {G : J → Input I → Bool} {H : Input J → Bool}
    {F : Face I} {f : Input I → Bool} {i : I} {j k h : J} {x : Input I} {y : Input J}

def record (B : J → Finset I) (j : J) (y : Input J) :=
  (neighbors B j).filter fun k => y k = true

theorem recorded (uses : Uses B G) (force : Forces B G) (good : Untouched B G F)
    (mem : i ∈ B j)
    (keep : ∀ k, gates G F (Splice.pin i false x) k = gates G F (Splice.pin i true x) k →
      y k = gates G F (Splice.pin i false x) k)
    (ne : k ≠ j) :
    gates G (impose B G F j (record B j y)) x k = y k := by
  by_cases near : k ∈ neighbors B j
  · by_cases live : Varies (rest (G k) F)
    · rw [gates, imposed_gate force live near]
      simp [record, near]
    have eq : rest (G k) F (Splice.pin i false x) = rest (G k) F (Splice.pin i true x) :=
      Classical.byContradiction fun d => live ⟨_, _, d⟩
    rw [keep k eq]
    exact constant_gate good live _ _ _ _
  have fixed (b : Bool) : rest (G k) F (Splice.pin i b x) = rest (G k) F x := by
    apply outside_same uses near ne
    intro t out
    have diff : t ≠ i := by rintro rfl; exact out mem
    simp [Splice.pin, diff]
  rw [keep k ((fixed false).trans (fixed true).symm)]
  exact (preserved_gate uses near _ _ _).trans (fixed false).symm

theorem record_context (uses : Uses B G) (force : Forces B G) (good : Untouched B G F)
    (mem : i ∈ B j)
    (keep : ∀ k, gates G F (Splice.pin i false x) k = gates G F (Splice.pin i true x) k →
      y k = gates G F (Splice.pin i false x) k)
    (H : Input J → Bool) (v : Bool) :
    context H B G F j (record B j y) x v = H (Splice.pin j v y) := by
  apply congrArg H
  funext k
  by_cases ne : k = j
  · simp [Splice.pin, ne]
  simp [Splice.pin, ne, recorded uses force good mem keep ne]

variable [Fintype I]

/-- The record counts only the neighbors of the chosen slot, including
neighbors whose common positions were already pinned at the start. -/
theorem edge_record (uses : Uses B G) (force : Forces B G) (good : Untouched B G F)
    (comp : ∀ x, f x = H (fun k => G k x)) (up : Monotone H)
    (mem : i ∈ B h) (edge : Splice.edge (rest f F) i x = true) :
    ∃ j ∈ insert h (neighbors B h), ∃ p ⊆ neighbors B j,
      i ∈ support (rest (G j) F) ∧
      Splice.Active (rest f (impose B G F j p)) (support (rest (G j) F)) x := by
  have diff : H (gates G F (Splice.pin i false x)) ≠ H (gates G F (Splice.pin i true x)) := by
    simpa only [gates, rest, comp] using Splice.edge_iff.mp edge
  obtain ⟨j, z, change, keep, pivot⟩ := changing H diff
  have inside : i ∈ support (rest (G j) F) :=
    mem_support.mpr ⟨x, Splice.edge_iff.mpr change⟩
  have hj := uses.support F j inside
  let p := record B j z
  have moves : context H B G F j p x false ≠ context H B G F j p x true := by
    unfold p
    rw [record_context uses force good hj keep, record_context uses force good hj keep]
    exact Splice.edge_iff.mp pivot
  refine ⟨j, related mem hj, p, filter_subset _ _, inside,
    Splice.pin i false x, Splice.pin i true x, ?_⟩
  simp only [section_eq uses force good comp,
    monotone_bit (context_mono up B G F j p x) moves]
  exact change

def witnesses (B : J → Finset I) (G : J → Input I → Bool) (f : Input I → Bool) (F : Face I)
    (i : I) (j : J) (p : Finset J) : Finset (Input I) :=
  univ.filter fun x => i ∈ support (rest (G j) F) ∧
    Splice.Active (rest f (impose B G F j p)) (support (rest (G j) F)) x

theorem mem_witnesses {p : Finset J} :
    x ∈ witnesses B G f F i j p ↔ i ∈ support (rest (G j) F) ∧
      Splice.Active (rest f (impose B G F j p)) (support (rest (G j) F)) x := by
  simp only [witnesses, mem_filter, mem_univ, true_and]

theorem large_bucket {X Y : Type} [DecidableEq X] {U : Finset X} {A : Finset Y}
    {b : ℕ} {V : Y → Finset X} (live : U.Nonempty) (cap : A.card ≤ b)
    (cover : U ⊆ A.biUnion V) :
    ∃ j ∈ A, (V j).Nonempty ∧ U.card ≤ b * (V j).card := by
  obtain ⟨x, hx⟩ := live
  obtain ⟨i, hi, mem⟩ := mem_biUnion.mp (cover hx)
  obtain ⟨j, hj, best⟩ := exists_max_image A (fun i => (V i).card) ⟨i, hi⟩
  refine ⟨j, hj, card_pos.mp ((card_pos.mpr ⟨x, mem⟩).trans_le (best i hi)), ?_⟩
  have total := ((card_le_card cover).trans card_biUnion_le).trans (sum_le_sum best)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at total
  exact total.trans (Nat.mul_le_mul_right _ cap)

/-- The fraction lost in recording is bounded by the closed degree
times the number of binary assignments of the open neighborhood. -/
theorem record_bound (uses : Uses B G) (force : Forces B G) (good : Untouched B G F)
    (comp : ∀ x, f x = H (fun k => G k x)) (up : Monotone H) {Δ : ℕ}
    (degree : ∀ j, (neighbors B j).card ≤ Δ)
    (mem : i ∈ B h) (live : (pivots (rest f F) i).Nonempty) :
    ∃ j ∈ insert h (neighbors B h), ∃ p ⊆ neighbors B j,
      (witnesses B G f F i j p).Nonempty ∧
      (pivots (rest f F) i).card ≤ ((Δ+1)*2^Δ) * (witnesses B G f F i j p).card := by
  let V (j : J) := (neighbors B j).powerset.biUnion (witnesses B G f F i j)
  have cap : (insert h (neighbors B h)).card ≤ Δ+1 := by
    rw [card_insert_of_not_mem (not_neighbor _ _)]
    exact Nat.succ_le_succ (degree h)
  have cover : pivots (rest f F) i ⊆ (insert h (neighbors B h)).biUnion V := by
    intro x hx
    have edge : Splice.edge (rest f F) i x = true := Splice.edge_iff.mpr (mem_filter.mp hx).2
    obtain ⟨j, near, p, sub, inside, active⟩ := edge_record uses force good comp up mem edge
    exact mem_biUnion.mpr ⟨j, near, mem_biUnion.mpr ⟨p, mem_powerset.mpr sub,
      mem_filter.mpr ⟨mem_univ _, inside, active⟩⟩⟩
  obtain ⟨j, near, nonempty, charge⟩ := large_bucket live cap cover
  have words : (neighbors B j).powerset.card ≤ 2^Δ := by
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (degree j)
  obtain ⟨p, hp, active, paid⟩ := large_bucket (V := witnesses B G f F i j)
    nonempty words (Subset.refl _)
  exact ⟨j, near, p, mem_powerset.mp hp, active, by
    rw [Nat.mul_assoc]
    exact charge.trans (Nat.mul_le_mul_left _ paid)⟩

end Direct.Section.Skip
