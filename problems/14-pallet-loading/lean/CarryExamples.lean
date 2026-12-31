import DigitCarry

/-! Direct execution and public theorem signatures. -/
namespace PalletLoading.DigitCarry.Examples
open PalletLoading.DigitCarry

-- Negative right-hand side. The unique solution is (2,7).
def sample : Sparse 2 2 := fun i =>
  if i.val = 0 then [(0,1),(1,-1)] else [(0,1),(1,1)]
def rhs : State 2 := fun i => if i.val = 0 then -5 else 9

#guard accept sample rhs 4
#guard !accept sample (fun i => if i.val = 0 then -4 else 9) 4
#guard solve sample rhs 3
#guard !solve sample rhs 2
#eval (accept sample rhs 4, solve sample rhs 3, solve sample rhs 2)

-- Insufficient digit budget for the RHS. Zero-terminal acceptance alone
-- would test only its low digits. The exact test keeps the remaining target.
def zeroRow : Sparse 1 1 := fun _ => []
#guard accept zeroRow (fun _ => -8) 3
#guard !solve zeroRow (fun _ => -8) 3
#guard !accept zeroRow (fun _ => -8) 4

-- A signed example beyond machine-word size. Both variables fit in 256 bits.
def huge : State 2 := fun i =>
  if i.val = 0 then -((2:ℤ)^255) + 2 else 2^255 + 4
#guard accept sample huge 256
#guard !solve sample huge 255
#eval (accept sample huge 256, solve sample huge 255, (reachable sample huge 256).card)

example {m n b : ℕ} (A : Sparse m n) (r : State m) (h : ∀ i, (r i).natAbs < 2^b) :
    accept A r b = true ↔
      ∃ x : Fin n → ℕ, (∀ j, x j < 2^b) ∧ ∀ i, dot (A i) x = r i :=
  accept_iff A h

example {m n b : ℕ} (A : Sparse m n) (r : State m) :
    solve A r b = true ↔
      ∃ x : Fin n → ℕ, (∀ j, x j < 2^b) ∧ ∀ i, dot (A i) x = r i :=
  solve_iff A r b

example {m n b : ℕ} (A : Sparse m n) (r : State m) (h : ∀ i, weight (A i) ≤ 3) :
    (reachable A r b).card ≤ 9^m :=
  reachable_card A r b 3 h
end PalletLoading.DigitCarry.Examples
