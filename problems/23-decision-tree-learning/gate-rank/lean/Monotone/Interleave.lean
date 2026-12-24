import Monotone.Uniform

/-! A counting form of the interleaving bound. All actions may be chosen
from the past. The schedule is an ordinary binary tree of fair observations,
with the local state updated in exactly one experiment per step. -/

namespace CubeTree.Interleave
open Function Finset

inductive Protocol (I X : Type) where
| done
| step (i : I) (l r : X) (a b : Protocol I X)

variable {I X : Type} [DecidableEq I]

def Allowed (legal : I → X → X → X → Prop) : Protocol I X → (I → X) → Prop
| .done, _ => True
| .step i l r a b, x =>
    legal i (x i) l r ∧ Allowed legal a (update x i l) ∧ Allowed legal b (update x i r)

def Won (test : I → X → Prop) (S : Finset I) (x : I → X) : Prop :=
  ∀ i ∈ S, test i (x i)

open scoped Classical in
/-- Count successful d-bit transcripts ending within the budget.
Unused flips after an early stop are counted in full. -/
noncomputable def wins (test : I → X → Prop) (S : Finset I) :
    Protocol I X → ℕ → (I → X) → ℕ
| .done, d, x => if Won test S x then 2^d else 0
| .step .., 0, _ => 0
| .step i l r a b, d+1, x =>
    wins test S a d (update x i l) + wins test S b d (update x i r)

def total (V : I → X → ℕ) (S : Finset I) (x : I → X) : ℕ :=
  ∏ i ∈ S, V i (x i)

lemma outside (V : I → X → ℕ) (x : I → X) (i : I) (u : X)
    {S : Finset I} (notIn : i ∉ S) :
    total V S (update x i u) = total V S x := by
  apply prod_congr rfl
  intro j hj
  rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]

lemma change (V : I → X → ℕ) (x : I → X) (i : I) (u : X)
    {S : Finset I} (here : i ∈ S) :
    total V S (update x i u) = V i u * total V (S.erase i) x := by
  rw [← outside V x i u (show i ∉ S.erase i by simp)]
  unfold total
  rw [← mul_prod_erase S _ here]
  simp only [update_self]

lemma pairBound (V : I → X → ℕ) (S : Finset I) (x : I → X)
    (i : I) (l r : X) (h : V i l + V i r ≤ 2 * V i (x i)) :
    total V S (update x i l) + total V S (update x i r) ≤ 2 * total V S x := by
  by_cases hi : i ∈ S
  · rw [change _ _ _ _ hi, change _ _ _ _ hi, ← add_mul]
    have hi' : total V S x = V i (x i) * total V (S.erase i) x :=
      (mul_prod_erase S (fun j => V j (x j)) hi).symm
    rw [hi', ← mul_assoc]
    exact Nat.mul_le_mul_right _ h
  · rw [outside _ _ _ _ hi, outside _ _ _ _ hi, two_mul]

lemma payout (S : Finset I) (m : I → ℕ) (V : I → X → ℕ) (x : I → X)
    (h : ∀ i ∈ S, m i ≤ V i (x i)) :
    (∏ i ∈ S, m i) ≤ total V S x := by
  unfold total
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t notIn ih =>
    rw [prod_insert notIn, prod_insert notIn]
    exact Nat.mul_le_mul (h a (mem_insert_self _ _))
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

/-- For fair binary observations the number of successful d-bit strings
times the product of the local denominators is bounded by 2^d times
the product of local starting values. Arbitrary local payoffs may vary
from state to state provided they satisfy the two pointwise inequalities. -/
theorem product (legal : I → X → X → X → Prop) (test : I → X → Prop)
    (m : I → ℕ) (V : I → X → ℕ)
    (endPay : ∀ i s, test i s → m i ≤ V i s)
    (super : ∀ i s l r, legal i s l r → V i l + V i r ≤ 2 * V i s)
    (S : Finset I) (t : Protocol I X) (x : I → X) (d : ℕ)
    (allowed : Allowed legal t x) :
    wins test S t d x * (∏ i ∈ S, m i) ≤ 2^d * total V S x := by
  induction t generalizing x d with
  | done =>
    rw [wins]
    split
    · rename_i good
      exact Nat.mul_le_mul_left _ (payout S m V x fun i hi => endPay i _ (good i hi))
    · simp
  | step i l r a b ha hb =>
    cases d with
    | zero => simp [wins]
    | succ d =>
      obtain ⟨act, al, ar⟩ := allowed
      have h := Nat.add_le_add (ha _ d al) (hb _ d ar)
      rw [← Nat.mul_add] at h
      rw [wins,add_mul,pow_succ,mul_assoc]
      exact h.trans (Nat.mul_le_mul_left _ (pairBound V S x i l r (super i _ l r act)))

end CubeTree.Interleave
