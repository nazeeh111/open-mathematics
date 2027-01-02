import Direct.SectionSpliceQueries

/-!
# Number of distinct target words requested for one anchor

Count the positive-word test, all relevance checks and every mask in the
adaptive transcript. For a surviving support, another six target labels
per word and coordinate suffice to read its proposed switch.
-/

open Finset UniformBarrier
namespace Direct.Section.Splice

variable {A I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {m : ℕ}

omit [DecidableEq I] in
private theorem batch_bound {S : Finset A} {Q : A → Finset (Input I)}
    (cap : ∀ a, (Q a).card ≤ m) : (S.biUnion Q).card ≤ S.card * m := by
  apply card_biUnion_le.trans
  rw [← Nat.nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun a _ => cap a

omit [DecidableEq I] in
private theorem rows_bound [Fintype A] {Q : A → Finset (Input I)}
    (cap : ∀ a, (Q a).card ≤ m) : (univ.biUnion Q).card ≤ Fintype.card A * m := by
  simpa only [card_univ] using batch_bound (S := univ) cap

theorem endpoints_bound (i : I) (x : Input I) : (endpoints i x).card ≤ 2 :=
  (card_insert_le _ _).trans (by rw [card_singleton])

theorem seed_bound (W : J → Input (I ⊕ I)) (i : I) :
    (seed W i).card ≤ Fintype.card J * 2 :=
  rows_bound (fun _ => endpoints_bound _ _)

theorem track_bound (W : J → Input (I ⊕ I)) (i : I) :
    (track W i).card ≤ Fintype.card I * (Fintype.card J * 4) :=
  rows_bound fun _ => rows_bound fun _ =>
    (card_union_le _ _).trans (Nat.add_le_add (endpoints_bound _ _) (endpoints_bound _ _))

theorem probes_bound (i : I) (t : Finset I × Finset I) (z : Input (I ⊕ I)) :
    (probes i t z).card ≤ 6 :=
  (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (endpoints_bound _ _) (endpoints_bound _ _))) (endpoints_bound _ _))

theorem masks_bound (W : J → Input (I ⊕ I)) (order : List I) (f : Event I) (i : I) :
    (masks W order f i).card ≤ (Fintype.card I - 1) * order.length^2 * (Fintype.card J * 6) := by
  unfold masks
  apply (batch_bound (m := Fintype.card J * 6) (fun _ =>
    rows_bound (fun _ => probes_bound _ _ _))).trans
  exact Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (transcript_length _ _))

theorem readings_bound (W : J → Input (I ⊕ I)) (i : I) (w : Input I) (U : Finset I) :
    (readings W i w U).card ≤ Fintype.card I * (Fintype.card J * 6) :=
  rows_bound fun _ => rows_bound fun _ =>
    (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (endpoints_bound _ _) (endpoints_bound _ _))) (endpoints_bound _ _))

def discoveryCost (n rows orderLength : ℕ) :=
  rows * 2 + (n * (rows * 4) + (n-1) * orderLength^2 * (rows * 6))

variable [LinearOrder J] {W : J → Input (I ⊕ I)} {order : List I}
    {f : Event I} {i : I} {b d p q : ℕ}

theorem questions_positive {w : Input I} (found : positive W (edge f i) = some w)
    (order : List I) (b : ℕ) :
    (questions W order f i b).card ≤
      discoveryCost (Fintype.card I) (Fintype.card J) order.length +
      (supports W order (edge f i) (b-1)).card * (Fintype.card I * (Fintype.card J * 6)) := by
  simp only [questions, found, discoveryCost]
  rw [Nat.add_assoc]
  exact (card_union_le _ _).trans (Nat.add_le_add (seed_bound _ _)
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (track_bound _ _) (masks_bound _ _ _ _)))
      (batch_bound (readings_bound W i w)))))

theorem questions_bound (h : Universal W (6*d)) (c : Certified f d)
    (all : order.toFinset = univ)
    (dense : p * 2 ^ Fintype.card I ≤ q * (Price.solutions (edge f i)).card) (b : ℕ) :
    (questions W order f i b).card * p ≤
      discoveryCost (Fintype.card I) (Fintype.card J) order.length * p +
      (2^(b-1) * q) * (Fintype.card I * (Fintype.card J * 6)) := by
  cases found : positive W (edge f i) with
  | none =>
    simp only [questions, found, union_empty, discoveryCost]
    exact le_trans (Nat.mul_le_mul_right p ((seed_bound W i).trans (Nat.le_add_right _ _)))
      (Nat.le_add_right _ _)
  | some w =>
    have fac := table_factors (h.exact (c.edge i)) all
    apply (Nat.mul_le_mul_right p (questions_positive found order b)).trans
    rw [Nat.add_mul, supports_eq h (c.edge i) all ⟨w, positive_sound found⟩,
      Nat.mul_right_comm (Price.unions _ _).card]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Price.unions_bound fac dense (b-1))) _

end Direct.Section.Splice
