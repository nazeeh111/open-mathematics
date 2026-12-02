import Std

namespace DecisionTreeLearning.OverlapBudget

inductive Trace where
  | table (variables : Nat)
  | split (variables : Nat) (zero one : Trace)

def Trace.active : Trace → Nat
  | .table m | .split m _ _ => m

def Trace.steps : Trace → Nat
  | .table _ => 0
  | .split _ l r => l.steps + r.steps + 1

def Trace.Valid (k : Nat) : Trace → Prop
  | .table m => m ≤ k
  | .split m l r => k < m ∧ l.active < m ∧ r.active < m ∧
      l.active + r.active ≤ m - 1 + k ∧ l.Valid k ∧ r.Valid k

theorem steps_bound {k : Nat} (t : Trace) (ok : t.Valid k) :
    t.steps ≤ t.active - k := by
  induction t with
  | table m => simp [Trace.steps]
  | split m l r il ir =>
    obtain ⟨hm, hl, hr, hsum, vl, vr⟩ := ok
    have a := il vl
    have b := ir vr
    simp only [Trace.steps, Trace.active]
    omega

def Trace.unfoldedLeaves : Trace → Nat
  | .table m => 2^m
  | .split _ l r => l.unfoldedLeaves + r.unfoldedLeaves

theorem table_budget {k : Nat} (t : Trace) (ok : t.Valid k) :
    t.unfoldedLeaves ≤ (t.steps + 1) * 2^k := by
  induction t with
  | table m =>
    change 2^m ≤ (0 + 1) * 2^k
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ k from ok)
  | split m l r il ir =>
    have a := il ok.2.2.2.2.1
    have b := ir ok.2.2.2.2.2
    change l.unfoldedLeaves + r.unfoldedLeaves ≤ (l.steps + r.steps + 1 + 1) * 2^k
    rw [show l.steps + r.steps + 1 + 1 = (l.steps + 1) + (r.steps + 1) by omega, Nat.add_mul]
    exact Nat.add_le_add a b

theorem leaf_bound {k : Nat} (t : Trace) (ok : t.Valid k) :
    t.unfoldedLeaves ≤ (t.active - k + 1) * 2^k :=
  Nat.le_trans (table_budget t ok) (Nat.mul_le_mul_right _ (Nat.add_le_add_right (steps_bound t ok) 1))

#print axioms leaf_bound
end DecisionTreeLearning.OverlapBudget
