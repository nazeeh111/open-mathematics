import Direct.FairWitness
import Direct.FairLeaves
import Direct.FairPartition

/-! Every level of the actual iteration, including the approximate
output constraint. No circuit, averaging, or partition hypotheses are
left to the user. -/

open UniformBarrier Finset
noncomputable section
namespace Direct.UniformCost
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 8000

/-- The type of coordinates is part of a level. Using a product type
makes the copy containing any queried bit explicit. -/
structure Stage (j : ℕ) where
  Coord : Type
  [eq : DecidableEq Coord]
  [finite : Fintype Coord]
  dim : Fintype.card Coord = 12^(j+1)
  target : Input Coord → Bool
  layout : Cells target (4^(j+1))
  least : Lower target (4^(j+1))
  cost : Bound target ((9/2)^(j+1))
  solution : Witness target ((9/2)^(j+1))

attribute [instance] Stage.eq Stage.finite

def first : Stage 0 where
  Coord := Gate.Index
  dim := by simp [Gate.Index,Gate.A,Gate.D]
  target := Gate.gate
  layout := by simpa using Gate.cells
  least := by simpa using Gate.minimum
  cost := by simpa using Gate.certified
  solution := by simpa using Gate.witness

def Stage.grow {j : ℕ} (p : Stage j) : Stage (j+1) where
  Coord := Gate.Index × p.Coord
  dim := by
    rw [Fintype.card_prod,p.dim,show Fintype.card Gate.Index = 12 by
      simp [Gate.Index,Gate.A,Gate.D], pow_succ (12:ℕ) (j+1),mul_comm]
  target := compose Gate.gate p.target
  layout := by
    rw [pow_succ (4:ℕ) (j+1),mul_comm]
    exact Gate.cells.comp p.layout
  least := by
    rw [pow_succ (4:ℕ) (j+1),mul_comm]
    exact Gate.minimum.comp p.least
  cost := by
    rw [pow_succ (9/2:ℚ) (j+1)]
    exact Gate.certified.comp p.cost
  solution := by
    rw [pow_succ (9/2:ℚ) (j+1)]
    exact Gate.witness.comp p.solution

def stage : ∀ j, Stage j
  | 0 => first
  | j+1 => (stage j).grow

theorem is_iterate (j : ℕ) :
    (stage (j+1)).target = compose Gate.gate (stage j).target := rfl

theorem dimension (j : ℕ) :
    Fintype.card (stage j).Coord = 12^(j+1) := (stage j).dim

theorem partition (j : ℕ) :
    (∃ p : Input (stage j).Coord → Finset (stage j).Coord,
      (∀ x, (p x).card = 4^(j+1)) ∧
      ∀ x y, (∀ i ∈ p x, x i = y i) →
        p x = p y ∧ (stage j).target x = (stage j).target y) ∧
    (∀ (x : Input (stage j).Coord) (S : Finset (stage j).Coord),
      (∀ y, (∀ i ∈ S, x i = y i) → (stage j).target x = (stage j).target y) →
      4^(j+1) ≤ S.card) :=
  ⟨⟨(stage j).layout.pins,(stage j).layout.width,(stage j).layout.stable⟩,(stage j).least⟩

theorem actual (j : ℕ) :
    ∃ T : DTree (stage j).Coord,
      (∀ x, T.run x = (stage j).target x) ∧
      ∑ x, reads T x = (9/2:ℚ)^(j+1) * Fintype.card (Input (stage j).Coord) :=
  ⟨(stage j).solution.tree,(stage j).solution.exactOn,(stage j).solution.average⟩

theorem half (j : ℕ) (b : Bool) :
    2 * (univ.filter fun x => (stage j).target x = b).card =
      Fintype.card (Input (stage j).Coord) := by
  have h := (stage j).solution.fair b
  simp only [flag,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

def miss {I : Type} [DecidableEq I] [Fintype I] (f : Input I → Bool) (T : DTree I) :=
  (univ.filter fun x => T.run x ≠ f x).card

theorem corr {I : Type} [DecidableEq I] [Fintype I] (f : Input I → Bool) (T : DTree I) :
    (∑ x, if T.run x = f x then (1:ℚ) else -1) =
    (Fintype.card (Input I) : ℚ) - 2 * miss f T := by
  have e (x) : (if T.run x = f x then (1:ℚ) else -1) =
      1 - 2 * (if T.run x ≠ f x then (1:ℚ) else 0) := by
    by_cases h : T.run x = f x <;> norm_num [h]
  simp only [e,sum_sub_distrib,← mul_sum,← sum_filter,sum_const,card_univ,
    nsmul_eq_mul,mul_one,miss]

theorem all_costs (j : ℕ) (T : DTree (stage j).Coord) :
    (9/2:ℚ)^(j+1) *
      (Fintype.card (Input (stage j).Coord) - 2 * (miss (stage j).target T : ℚ)) ≤
        ∑ x, reads T x := by
  rw [← corr]
  exact average_cost (stage j).cost T

theorem all_sizes (j k : ℕ) (T : DTree (stage j).Coord) (size : T.leaves ≤ 2^k) :
    (9/2:ℚ)^(j+1) *
      (Fintype.card (Input (stage j).Coord) - 2 * (miss (stage j).target T : ℚ)) ≤
      (Fintype.card (Input (stage j).Coord) : ℚ) * k := by
  rw [← corr]
  exact leaf_bound (stage j).cost T k size

theorem small_error (j k : ℕ) (T : DTree (stage j).Coord)
    (err : 3 * miss (stage j).target T ≤ Fintype.card (Input (stage j).Coord))
    (size : T.leaves ≤ 2^k) :
    (9/2:ℚ)^(j+1) ≤ 3 * k := by
  have a : (3:ℚ) * miss (stage j).target T ≤ Fintype.card (Input (stage j).Coord) :=
    by exact_mod_cast err
  have b := all_sizes j k T size
  have p := mul_le_mul_of_nonneg_left a (stage j).cost.nonneg
  have c : (0:ℚ) < Fintype.card (Input (stage j).Coord) :=
    by exact_mod_cast (Fintype.card_pos (α := Input (stage j).Coord))
  apply le_of_mul_le_mul_left _ c
  linarith only [p,b]

end Direct.UniformCost
