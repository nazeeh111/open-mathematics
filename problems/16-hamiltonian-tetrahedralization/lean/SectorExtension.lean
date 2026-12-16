import Std

/-!
An arbitrary length chain of sectors ending at one retained cell.
The integer labels for p,x,b₀,b₁,... are 0,1,2,3,... . The k upper
cells have even indices below 2k, the k lower ones odd indices, and
the final sector has index 2k.
-/
namespace SectorExtension

def cell (k u : Nat) : List Nat :=
  if u = 2*k then [0,1,2,k+3]
  else [u%2, 2, u/2+3, u/2+4]

def visit (k i : Nat) :=
  if i < k then 2*(k-1-i) else if i < 2*k then 2*(i-k)+1 else 2*k

def position (k u : Nat) :=
  if u = 2*k then 2*k else if u%2 = 0 then k-1-u/2 else k+u/2

theorem permutation (k : Nat) :
    (∀ i ≤ 2*k, visit k i ≤ 2*k ∧ position k (visit k i) = i) ∧
    (∀ u ≤ 2*k, position k u ≤ 2*k ∧ visit k (position k u) = u) := by
  constructor <;> intro i hi <;> unfold position visit
  all_goals repeat' split
  all_goals omega

theorem cells (k u : Nat) (hk : 0 < k) (hu : u ≤ 2*k) :
    (cell k u).Nodup ∧ (cell k u).length = 4 ∧ ∀ v ∈ cell k u, v ≤ k+3 := by
  unfold cell
  split <;> simp <;> omega

def share (a b : List Nat) : Prop :=
  ∃ i j l : Nat, i < j ∧ j < l ∧ i ∈ a ∧ j ∈ a ∧ l ∈ a ∧ i ∈ b ∧ j ∈ b ∧ l ∈ b

theorem adjacent (k i : Nat) (h : i < 2*k) :
    share (cell k (visit k i)) (cell k (visit k (i+1))) := by
  have hk : 0 < k := by omega
  by_cases h₀ : i+1 < k
  · refine ⟨0,2,k-1-i+3,?_⟩
    simp [visit, cell, show i < k by omega, h₀, show 2*(k-1-i) ≠ 2*k by omega,
      show 2*(k-1-(i+1)) ≠ 2*k by omega] <;> omega
  by_cases h₁ : i+1 = k
  · refine ⟨2,3,4,?_⟩
    simp [visit, cell, show i < k by omega, h₁, show k < 2*k by omega,
      show 2*(k-1-i) ≠ 2*k by omega, show 1 ≠ 2*k by omega] <;> omega
  by_cases h₂ : i+1 < 2*k
  · refine ⟨1,2,i-k+4,?_⟩
    simp [visit, cell, show ¬ i < k by omega, h₀, h₂, h,
      show 2*(i-k)+1 ≠ 2*k by omega, show 2*(i+1-k)+1 ≠ 2*k by omega] <;> omega
  refine ⟨1,2,k+3,?_⟩
  simp [visit, cell, show ¬ i < k by omega, h₀, h₂, h,
    show 2*(i-k)+1 ≠ 2*k by omega] <;> omega

theorem contacts (k : Nat) (hk : 0 < k) :
    cell k (visit k 0) = [0,2,k+2,k+3] ∧
    cell k (visit k (2*k)) = [0,1,2,k+3] := by
  simp [visit, cell, hk, show ¬ 2*k < k by omega, show 2*(k-1) ≠ 2*k by omega] <;> omega

/-- At a retained cell with h assigned chains and d used contacts,
there are enough free ends to append every chain except possibly one. -/
theorem spare (h d : Nat) (charges : h + d ≤ 3) (used : d ≤ 2) :
    h - 1 ≤ 2 - d ∧ d + (h-1) ≤ 2 := by omega

#print axioms permutation
#print axioms cells
#print axioms adjacent
#print axioms contacts
#print axioms spare
end SectorExtension
