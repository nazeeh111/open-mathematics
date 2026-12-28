import Direct.FairEntropy

/-!
A separate restatement of the uniform partition theorem. Level j+1
uses the actual matching gate. The size inequality uses integer powers,
so no precision is lost by rounding a logarithm.
-/
open Finset UniformBarrier Direct.UniformCost
noncomputable section
namespace CheckFair

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8000

def questions {I : Type} : UniformBarrier.Tree I → Input I → ℚ
  | .leaf _, _ => 0
  | .ask i l r, x => 1 + (if x i then questions r x else questions l x)

theorem compatible {I : Type} (t : UniformBarrier.Tree I) (x : Input I) :
    questions t x = reads t x := by
  induction t with
  | leaf => rfl
  | ask i l r il ir => simp only [questions,reads,il,ir]

/-- The truth table in ordinary binary address order. These are the
zero-based indices in the eight data bits. -/
def lookup (x : Input Gate.A) : Gate.D :=
  (![0,6,4,4,2,6,2,1,0,3,7,3,5,5,7,1] : Fin 16 → Fin 8)
    ⟨((x 0).toNat*8 + (x 1).toNat*4 + (x 2).toNat*2 + (x 3).toNat) % 16,
      Nat.mod_lt _ (by decide)⟩

theorem first_table (x : Input Gate.Index) :
    Gate.gate x = x (.inr (lookup fun i => x (.inl i))) := by
  have e : ∀ a b c d : Bool, Gate.index ![a,b,c,d] = lookup ![a,b,c,d] := by
    decide +kernel
  let z : Input Gate.A := fun i => x (.inl i)
  have h := e (z 0) (z 1) (z 2) (z 3)
  rw [Gate.vector4] at h
  change x (.inr (Gate.index z)) = x (.inr (lookup z))
  rw [h]

theorem base : (stage 0).target = Gate.gate := rfl

theorem iteration (j : ℕ) (x : Input (Gate.Index × (stage j).Coord)) :
    (stage (j+1)).target x =
    Gate.gate (fun i => (stage j).target (fun r => x (i,r))) := rfl

theorem dimensions (j : ℕ) : Fintype.card (stage j).Coord = 12^(j+1) :=
  dimension j

theorem balance (j : ℕ) :
    2 * (univ.filter fun x => (stage j).target x = true).card =
      Fintype.card (Input (stage j).Coord) :=
  half j true

theorem cells (j : ℕ) :
    (∃ S : Input (stage j).Coord → Finset (stage j).Coord,
      (∀ x, (S x).card = 4^(j+1)) ∧
      ∀ x y, (∀ i ∈ S x, x i = y i) →
        S x = S y ∧ (stage j).target x = (stage j).target y) ∧
    (∀ x : Input (stage j).Coord, ∀ T : Finset (stage j).Coord,
        (∀ y, (∀ i ∈ T, x i = y i) → (stage j).target x = (stage j).target y) →
        4^(j+1) ≤ T.card) := partition j

theorem achieved (j : ℕ) :
    ∃ T : UniformBarrier.Tree (stage j).Coord,
      (∀ x, T.run x = (stage j).target x) ∧
      ∑ x, questions T x = (9/2:ℚ)^(j+1) * Fintype.card (Input (stage j).Coord) := by
  simp only [compatible]
  exact actual j

theorem expected (j : ℕ) (T : UniformBarrier.Tree (stage j).Coord) :
    (9/2:ℚ)^(j+1) *
      (Fintype.card (Input (stage j).Coord) -
       2 * ((univ.filter fun x => T.run x ≠ (stage j).target x).card : ℚ))
      ≤ ∑ x, questions T x := by
  simp only [compatible]
  exact all_costs j T

theorem leaves (j : ℕ) (T : UniformBarrier.Tree (stage j).Coord) :
    2^(9^(j+1) * (Fintype.card (Input (stage j).Coord) -
       2 * (univ.filter fun x => T.run x ≠ (stage j).target x).card)) ≤
    T.leaves ^ (Fintype.card (Input (stage j).Coord) * 2^(j+1)) :=
  integer_size j T

theorem third (j k : ℕ) (T : UniformBarrier.Tree (stage j).Coord)
    (few : 3 * (univ.filter fun x => T.run x ≠ (stage j).target x).card ≤
      Fintype.card (Input (stage j).Coord)) (small : T.leaves ≤ 2^k) :
    (9/2:ℚ)^(j+1) ≤ 3 * k := small_error j k T few small

/-- Uniform input and an independent public or private tape.
The probabilities permit arbitrary rational weights on finitely many
deterministic strategies. The common factor 1/(cube size) is canceled
from both sides. -/
theorem randomized (j : ℕ) {R : Type} [Fintype R]
    (p : R → ℚ) (hp : ∀ r, 0 ≤ p r) (sum_one : ∑ r, p r = 1)
    (T : R → UniformBarrier.Tree (stage j).Coord) :
    (9/2:ℚ)^(j+1) * (Fintype.card (Input (stage j).Coord) -
      2 * ∑ r, p r * ((univ.filter fun x => (T r).run x ≠ (stage j).target x).card : ℚ))
      ≤ ∑ r, p r * ∑ x, questions (T r) x := by
  let E := fun r => ((univ.filter fun x => (T r).run x ≠ (stage j).target x).card : ℚ)
  let U := (Fintype.card (Input (stage j).Coord) : ℚ)
  let C := (9/2:ℚ)^(j+1)
  have eg (r) : p r * (C * (U - 2 * E r)) =
      C * (p r * U - 2 * (p r * E r)) := by ring
  calc
    _ = ∑ r, p r * (C * (U - 2 * E r)) := by
      change C * (U - 2 * ∑ r, p r * E r) = _
      simp only [eg,← mul_sum,sum_sub_distrib,← sum_mul,sum_one,one_mul]
    _ ≤ _ := sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (expected j (T r)) (hp r)

end CheckFair
