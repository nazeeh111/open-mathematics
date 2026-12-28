import Direct.FairGate
import Direct.FairUpper

/-! An explicit optimal evaluation tree for the matching gate. Its
cost on each input is four or five. Two measure-preserving bijections
verify the conditional averages without treating the input table as
an axiom. -/
open Finset UniformBarrier
noncomputable section
namespace Direct.UniformCost.Gate
set_option maxHeartbeats 1200000

def readData (d : D) : UniformBarrier.Tree Index :=
  .ask (.inr d) (.leaf false) (.leaf true)

/-- First two address bits in conventional left-to-right order. -/
def tree : UniformBarrier.Tree Index :=
  .ask (.inl 0)
    (.ask (.inl 1)
      (.ask (.inl 2) (.ask (.inl 3) (readData 0) (readData 6)) (readData 4))
      (.ask (.inl 3) (readData 2) (.ask (.inl 2) (readData 6) (readData 1))))
    (.ask (.inl 1)
      (.ask (.inl 3) (.ask (.inl 2) (readData 0) (readData 7)) (readData 3))
      (.ask (.inl 2) (readData 5) (.ask (.inl 3) (readData 7) (readData 1))))

@[simp] theorem readData_run (x : Input Index) (d : D) :
    (readData d).run x = x (.inr d) := by
  simp [readData,UniformBarrier.Tree.run]

@[simp] theorem readData_reads (x : Input Index) (d : D) :
    reads (readData d) x = 1 := by
  simp [readData,reads]

theorem result (x : Input Index) : tree.run x = gate x := by
  cases a : x (.inl 0) <;> cases b : x (.inl 1) <;>
    cases c : x (.inl 2) <;> cases d : x (.inl 3) <;>
    simp [tree,UniformBarrier.Tree.run,a,b,c,d,gate,index]

def flipData (x : Input Index) : Input Index :=
  Sum.elim (fun i => x (.inl i)) (fun d => !(x (.inr d)))

def flipTail (x : Input Index) : Input Index :=
  Sum.elim (fun i => if i = 2 ∨ i = 3 then !(x (.inl i)) else x (.inl i))
    (fun d => x (.inr d))

theorem twice_data : Function.Involutive flipData := by
  intro x; funext i
  cases i <;> simp [flipData]

theorem twice_tail : Function.Involutive flipTail := by
  intro x; funext i
  rcases i with i|i
  · by_cases h : i = 2 ∨ i = 3 <;> simp [flipTail, h]
  rfl

theorem data_flip (x : Input Index) :
    gate (flipData x) = !gate x ∧ reads tree (flipData x) = reads tree x := by
  refine ⟨rfl,?_⟩
  simp [tree,reads,readData,flipData]

theorem tail_cost (x : Input Index) : reads tree (flipTail x) + reads tree x = 9 := by
  cases a : x (.inl 0) <;> cases b : x (.inl 1) <;>
    cases c : x (.inl 2) <;> cases d : x (.inl 3) <;>
    norm_num [tree,reads,readData,flipTail,a,b,c,d,
      show (0:A) ≠ 2 by decide,show (0:A) ≠ 3 by decide,
      show (1:A) ≠ 2 by decide,show (1:A) ≠ 3 by decide]

theorem cost_sum :
    2 * (∑ x, reads tree x) = (Fintype.card (Input Index) : ℚ) * 9 := by
  have eq : (∑ x, reads tree x) = ∑ x, reads tree (flipTail x) :=
    Fintype.sum_bijective flipTail twice_tail.bijective _ _ (fun _ => rfl) |>.symm
  rw [two_mul]
  conv_lhs => lhs; rw [eq]
  rw [← sum_add_distrib]
  simp [tail_cost]

theorem halve (b : Bool) (cost : Input Index → ℚ)
    (h : ∀ x, cost (flipData x) = cost x) :
    2 * (∑ x, flag b (gate x)*cost x) = ∑ x, cost x := by
  let w := fun x => flag b (gate x) * cost x
  have eq : (∑ x, w (flipData x)) = ∑ x, w x :=
    Fintype.sum_bijective flipData twice_data.bijective _ _ (fun _ => rfl)
  have add (x) : w (flipData x) + w x = cost x := by
    unfold w
    rw [h,(data_flip x).1]
    cases b <;> cases gate x <;> simp [flag]
  change 2 * (∑ x, w x) = _
  rw [two_mul]
  conv_lhs => lhs; rw [← eq]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => add i

theorem balanced (b : Bool) :
    2 * (∑ x, flag b (gate x)) = Fintype.card (Input Index) := by
  simpa using halve b (fun _ => 1) (fun _ => rfl)

def witness : Witness gate (9/2) where
  tree := tree
  exactOn := result
  fair := balanced
  cheap b := by
    have e := halve b (reads tree) (fun x => (data_flip x).2)
    linarith only [e,cost_sum,balanced b]

end Direct.UniformCost.Gate
