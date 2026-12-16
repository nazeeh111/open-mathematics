import GridWindows

/-!
Positive strip templates. All ranks are zero-based. The order of a
clause is reversed later, when the two banks of stamps are combined.
-/

namespace ThreeRows.Stamps

def count (k : Nat) := 4*k + 2
def threshold (k : Nat) := 4*k - 1
def signal (j : Nat) := 4*j + 1

def arrows (k : Nat) :=
  let h := threshold k
  (stampTest k).edges.toList ++ [⟨h,h+1,1⟩, ⟨h+2,h+1,0⟩]

def InjectiveOn (n : Nat) (r : Rank) : Prop :=
  ∀ i < n, ∀ j < n, r i = r j → i = j

def Fits (edges : List Arrow) (r : Rank) : Prop :=
  (∀ e ∈ edges, r e.a < r e.b) ∧
  (∀ e ∈ edges, ∀ f ∈ edges, e.page = f.page → Separated r e f)

instance (n : Nat) (r : Rank) : Decidable (InjectiveOn n r) := by
  unfold InjectiveOn
  infer_instance

instance (edges : List Arrow) (r : Rank) : Decidable (Fits edges r) := by
  unfold Fits Separated
  infer_instance

def Local (k : Nat) (r : Rank) : Prop :=
  InjectiveOn (count k) r ∧ Fits (arrows k) r ∧
  ∀ i < count k, 0 < i → r 0 < r i

def Template (k s : Nat) (r : Rank) : Prop :=
  let m := count k
  let cut := m - 4
  Local k r ∧
  (∀ i < m, r i < m) ∧
  r 0 = 0 ∧ r (m-1) < cut ∧ cut ≤ r (threshold k) ∧
  (∀ j < k, cut ≤ r (signal j) ↔ j = s) ∧
  (∀ e ∈ arrows k, e.page = 1 →
    ((r e.a < cut ↔ r e.b < cut) ∧
     (r e.b < r (m-1) ∨ r (m-1) < r e.a)))

instance (k s : Nat) (r : Rank) : Decidable (Template k s r) := by
  unfold Template Local
  dsimp only
  infer_instance

def variableWord (b : Bool) : List Nat :=
  if b then [0,3,2,1,4,9,6,7,8,5] else [0,9,6,3,4,5,2,7,8,1]

def clauseWord (j : Fin 3) : List Nat :=
  if j.val == 0 then [0,13,10,7,8,9,6,3,4,5,2,11,12,1]
  else if j.val == 1 then [0,3,2,1,4,13,10,7,8,9,6,11,12,5]
  else [0,3,4,7,6,5,2,1,8,13,10,11,12,9]

def vrank (b : Bool) : Rank := fun i => (variableWord b).idxOf i
def crank (j : Fin 3) : Rank := fun i => (clauseWord j).idxOf i

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem variable_templates : ∀ b : Bool, Template 2 b.toNat (vrank b) := by decide +kernel

theorem clause_templates : ∀ j : Fin 3, Template 3 j.val (crank j) := by decide +kernel

theorem edge_bounds : ∀ k < 4, 2 ≤ k → ∀ e ∈ arrows k,
    e.a < count k ∧ e.b < count k ∧ e.page < 2 ∧
    (e.page = 1 → e.a ≠ 0 ∧ e.b ≠ 0) := by
  intro k hk hk'
  have : k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl <;> decide +kernel

end ThreeRows.Stamps
