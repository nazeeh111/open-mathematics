import GTZ.Normalize
import GTZ.Dual

/-!
Twenty labels for the unordered triples and the action of a single row
exchange. Finite incidence and ordering facts are checked by reduction.
-/
noncomputable section
open Matrix
namespace GTZ

abbrev Pair := Fin 3 ⊕ Fin 3
def opp (t : Index) : Index := ⟨(t.val+10)%20, Nat.mod_lt _ (by decide)⟩
def row (t : Index) : Fin 3 := ⟨(t.val%10-1)/3%3, Nat.mod_lt _ (by decide)⟩
def col (t : Index) : Fin 3 := ⟨(t.val%10-1)%3, Nat.mod_lt _ (by decide)⟩
def swapLabel (t : Index) : Equiv.Perm Pair :=
  if t.val%10 = 0 then Equiv.refl _
  else Equiv.swap (.inl (col t)) (.inr (row t))
def labelPerm (t : Index) : Equiv.Perm Pair :=
  if t.val < 10 then swapLabel t else (Equiv.sumComm _ _).trans (swapLabel t)
def choose (π : Split) (t : Index) := (labelPerm t).trans π
def swapAt (i j : Fin 3) : Equiv.Perm Pair := Equiv.swap (.inl j) (.inr i)

/-- Each entry records the new triple label and the row order of the replacement.
The ordering and multiplicity checks below make the table self-verifying. -/
def steps : Index → Fin 3 → Fin 3 → Index × (Fin 3 → Fin 3) :=
  ![![![(1, ![0, 1, 2]), (2, ![0, 1, 2]), (3, ![0, 1, 2])], ![(4, ![0, 1, 2]), (5, ![0, 1, 2]), (6, ![0, 1, 2])], ![(7, ![0, 1, 2]), (8, ![0, 1, 2]), (9, ![0, 1, 2])]],
    ![![(0, ![0, 1, 2]), (2, ![1, 0, 2]), (3, ![2, 1, 0])], ![(4, ![0, 1, 2]), (19, ![0, 1, 2]), (18, ![0, 2, 1])], ![(7, ![0, 1, 2]), (16, ![0, 2, 1]), (15, ![0, 1, 2])]],
    ![![(1, ![1, 0, 2]), (0, ![0, 1, 2]), (3, ![0, 2, 1])], ![(19, ![1, 0, 2]), (5, ![0, 1, 2]), (17, ![2, 0, 1])], ![(16, ![2, 0, 1]), (8, ![0, 1, 2]), (14, ![1, 0, 2])]],
    ![![(1, ![2, 1, 0]), (2, ![0, 2, 1]), (0, ![0, 1, 2])], ![(18, ![1, 2, 0]), (17, ![2, 1, 0]), (6, ![0, 1, 2])], ![(15, ![2, 1, 0]), (14, ![1, 2, 0]), (9, ![0, 1, 2])]],
    ![![(1, ![0, 1, 2]), (19, ![1, 0, 2]), (18, ![1, 2, 0])], ![(0, ![0, 1, 2]), (5, ![1, 0, 2]), (6, ![2, 1, 0])], ![(7, ![0, 1, 2]), (13, ![1, 2, 0]), (12, ![1, 0, 2])]],
    ![![(19, ![0, 1, 2]), (2, ![0, 1, 2]), (17, ![2, 1, 0])], ![(4, ![1, 0, 2]), (0, ![0, 1, 2]), (6, ![0, 2, 1])], ![(13, ![2, 1, 0]), (8, ![0, 1, 2]), (11, ![0, 1, 2])]],
    ![![(18, ![0, 2, 1]), (17, ![2, 0, 1]), (3, ![0, 1, 2])], ![(4, ![2, 1, 0]), (5, ![0, 2, 1]), (0, ![0, 1, 2])], ![(12, ![2, 0, 1]), (11, ![0, 2, 1]), (9, ![0, 1, 2])]],
    ![![(1, ![0, 1, 2]), (16, ![2, 0, 1]), (15, ![2, 1, 0])], ![(4, ![0, 1, 2]), (13, ![2, 1, 0]), (12, ![2, 0, 1])], ![(0, ![0, 1, 2]), (8, ![1, 0, 2]), (9, ![2, 1, 0])]],
    ![![(16, ![0, 2, 1]), (2, ![0, 1, 2]), (14, ![1, 2, 0])], ![(13, ![1, 2, 0]), (5, ![0, 1, 2]), (11, ![0, 2, 1])], ![(7, ![1, 0, 2]), (0, ![0, 1, 2]), (9, ![0, 2, 1])]],
    ![![(15, ![0, 1, 2]), (14, ![1, 0, 2]), (3, ![0, 1, 2])], ![(12, ![1, 0, 2]), (11, ![0, 1, 2]), (6, ![0, 1, 2])], ![(7, ![2, 1, 0]), (8, ![0, 2, 1]), (0, ![0, 1, 2])]],
    ![![(11, ![0, 1, 2]), (14, ![0, 1, 2]), (17, ![0, 1, 2])], ![(12, ![0, 1, 2]), (15, ![0, 1, 2]), (18, ![0, 1, 2])], ![(13, ![0, 1, 2]), (16, ![0, 1, 2]), (19, ![0, 1, 2])]],
    ![![(10, ![0, 1, 2]), (14, ![1, 0, 2]), (17, ![2, 1, 0])], ![(12, ![0, 1, 2]), (9, ![0, 1, 2]), (6, ![0, 2, 1])], ![(13, ![0, 1, 2]), (8, ![0, 2, 1]), (5, ![0, 1, 2])]],
    ![![(11, ![0, 1, 2]), (9, ![1, 0, 2]), (6, ![1, 2, 0])], ![(10, ![0, 1, 2]), (15, ![1, 0, 2]), (18, ![2, 1, 0])], ![(13, ![0, 1, 2]), (7, ![1, 2, 0]), (4, ![1, 0, 2])]],
    ![![(11, ![0, 1, 2]), (8, ![2, 0, 1]), (5, ![2, 1, 0])], ![(12, ![0, 1, 2]), (7, ![2, 1, 0]), (4, ![2, 0, 1])], ![(10, ![0, 1, 2]), (16, ![1, 0, 2]), (19, ![2, 1, 0])]],
    ![![(11, ![1, 0, 2]), (10, ![0, 1, 2]), (17, ![0, 2, 1])], ![(9, ![1, 0, 2]), (15, ![0, 1, 2]), (3, ![2, 0, 1])], ![(8, ![2, 0, 1]), (16, ![0, 1, 2]), (2, ![1, 0, 2])]],
    ![![(9, ![0, 1, 2]), (14, ![0, 1, 2]), (3, ![2, 1, 0])], ![(12, ![1, 0, 2]), (10, ![0, 1, 2]), (18, ![0, 2, 1])], ![(7, ![2, 1, 0]), (16, ![0, 1, 2]), (1, ![0, 1, 2])]],
    ![![(8, ![0, 2, 1]), (14, ![0, 1, 2]), (2, ![1, 2, 0])], ![(7, ![1, 2, 0]), (15, ![0, 1, 2]), (1, ![0, 2, 1])], ![(13, ![1, 0, 2]), (10, ![0, 1, 2]), (19, ![0, 2, 1])]],
    ![![(11, ![2, 1, 0]), (14, ![0, 2, 1]), (10, ![0, 1, 2])], ![(6, ![1, 2, 0]), (3, ![2, 1, 0]), (18, ![0, 1, 2])], ![(5, ![2, 1, 0]), (2, ![1, 2, 0]), (19, ![0, 1, 2])]],
    ![![(6, ![0, 2, 1]), (3, ![2, 0, 1]), (17, ![0, 1, 2])], ![(12, ![2, 1, 0]), (15, ![0, 2, 1]), (10, ![0, 1, 2])], ![(4, ![2, 0, 1]), (1, ![0, 2, 1]), (19, ![0, 1, 2])]],
    ![![(5, ![0, 1, 2]), (2, ![1, 0, 2]), (17, ![0, 1, 2])], ![(4, ![1, 0, 2]), (1, ![0, 1, 2]), (18, ![0, 1, 2])], ![(13, ![2, 1, 0]), (16, ![0, 2, 1]), (10, ![0, 1, 2])]]]

def step (t : Index) (i j : Fin 3) := (steps t i j).1
def reorder (t : Index) (i j : Fin 3) := (steps t i j).2

def unitAt (i j : Index) : ℤ := if j = i then 1 else 0
def occurs (i j : Index) : ℤ := ∑ a, ∑ b, unitAt (step i a b) j

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem opposite_correct : ∀ (t : Index) (k : Fin 3),
    labelPerm (opp t) (.inl k) = labelPerm t (.inr k) ∧
    labelPerm (opp t) (.inr k) = labelPerm t (.inl k) := by decide +kernel

theorem steps_correct : ∀ (t : Index) (i j k : Fin 3),
    labelPerm (step t i j) (.inl (reorder t i j k)) =
    labelPerm t (swapAt i j (.inl k)) := by decide +kernel

theorem coefficient_check : ∀ i j : Index,
    entry i j = 125 * unitAt i j - 25 * occurs i j +
      5 * occurs (opp i) j - unitAt (opp i) j := by decide +kernel

def nearSum (v : Vector20) (i : Index) : ℝ :=
  ∑ a, ∑ b, v (step i a b)

theorem hot_sum (v : Vector20) (i : Index) :
    (∑ j, (unitAt i j : ℝ) * v j) = v i := by
  simp [unitAt, ite_mul]

theorem reorder_bijective (t : Index) (i j : Fin 3) :
    Function.Bijective (reorder t i j) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun k l h => Sum.inl.inj ((swapAt i j).injective ((labelPerm t).injective
      ((steps_correct t i j k).symm.trans
        ((congrArg (fun a => labelPerm (step t i j) (.inl a)) h).trans
          (steps_correct t i j l))))),rfl⟩

theorem update_label (π : Split) (W : Rows) (t : Index) (i j : Fin 3) :
    ((topRows W (choose π t)).updateRow j (bottomRows W (choose π t) i)).det^2 =
      (topRows W (choose π (step t i j))).det^2 :=
  let e := Equiv.ofBijective _ (reorder_bijective t i j)
  let B := topRows W (choose π (step t i j))
  have eq : topRows W (exchange (choose π t) i j) =
      B.submatrix e (Equiv.refl _) :=
    Matrix.ext fun k l => congrArg (fun a => W (π a) l) (steps_correct t i j k).symm
  have hd := Matrix.abs_det_submatrix_equiv_equiv e (Equiv.refl _) B
  calc
    _ = (topRows W (exchange (choose π t) i j)).det^2 :=
      congrArg (fun A : Mat => A.det^2) (exchange_top W (choose π t) i j).symm
    _ = B.det^2 := by rw [eq, ← sq_abs, hd, sq_abs]

theorem chosen_complement (π : Split) (W : Rows) (t : Index) :
    topRows W (choose π (opp t)) = bottomRows W (choose π t) ∧
    bottomRows W (choose π (opp t)) = topRows W (choose π t) :=
  ⟨Matrix.ext fun a b => congrArg (fun k => W (π k) b) (opposite_correct t a).1,
   Matrix.ext fun a b => congrArg (fun k => W (π k) b) (opposite_correct t a).2⟩

def volumes (π : Split) (W : Rows) (t : Index) : ℝ :=
  (topRows W (choose π t)).det^2

theorem choose_near (π : Split) (W : Rows) (t : Index) :
    adjacent (topRows W (choose π t)) (bottomRows W (choose π t)) =
      nearSum (volumes π W) t :=
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => update_label π W t a b

def Filters (v : Vector20) : Prop :=
  ∀ i, Admissible (v i) (nearSum v i) (nearSum v (opp i)) (v (opp i))

theorem volume_filters (π : Split) (W : Rows) (hw : Passes W) :
    Filters (volumes π W) :=
  fun t =>
    have hb := choose_near π W (opp t)
    have hc := chosen_complement π W t
    have hbo : adjacent (bottomRows W (choose π t)) (topRows W (choose π t)) =
        nearSum (volumes π W) (opp t) := by
      simpa only [hc.1, hc.2] using hb
    have hv : volumes π W (opp t) = (bottomRows W (choose π t)).det^2 :=
      congrArg (fun A : Mat => A.det^2) hc.1
    by
      rw [← choose_near, ← hbo, hv]
      exact hw (choose π t)

theorem count_sum (v : Vector20) (t : Index) :
    (∑ j, (occurs t j : ℝ) * v j) = nearSum v t := by
  simp only [occurs, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun b _ => hot_sum v (step t a b))

theorem score_formula (v : Vector20) (t : Index) :
    scoreAt v t = 125 * v t - 25 * nearSum v t + 5 * nearSum v (opp t) - v (opp t) := by
  simp only [scoreAt, coefficient_check, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    sub_mul, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hot_sum, count_sum]

end GTZ
