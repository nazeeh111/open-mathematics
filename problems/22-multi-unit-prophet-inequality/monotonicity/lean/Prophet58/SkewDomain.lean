import Prophet58.DilationBudget
import Prophet58.MarginPairs

/-! The remaining set after the two-clock comparison, the spline
test and the bounds at short rejection budgets. Coordinates here
are (selection budget, rejection budget). -/
namespace Prophet58.Skew
open Finset Dilation

def remaining (k m : ℕ) :=
  18 ≤ m ∧ m < 125000 ∧ 5 ≤ k ∧ k < 44*m ∧
  (k < 8*m ∨ (m<57 ∧ k < 8*m+640)) ∧
  k*m < 625*(k+m) ∧ (2616 < k ∨ m < budget k)

def cap (k : ℕ) :=
  if k ≤ 2616 then min (budget k) 125000 else 125000

def ceilingM (k : ℕ) :=
  if k ≤ 625 then cap k-1 else min (cap k-1) ((625*k-1)/(k-625))

def low (k : ℕ) := max 18 (max (k/44+1) ((k-640)/8+1))
def high (k : ℕ) := max 57 (k/8+1)
def firstPart (k : ℕ) := Icc (low k) (min 56 (ceilingM k))
def secondPart (k : ℕ) := Icc (high k) (ceilingM k)
def slice (k : ℕ) := firstPart k ∪ secondPart k

variable {k m : ℕ}

attribute [local irreducible] budget
set_option maxHeartbeats 1200000

theorem ceiling_iff (hk : 5 ≤ k) (hm : 18 ≤ m) :
    m ≤ ceilingM k ↔ m < 125000 ∧ k*m < 625*(k+m) ∧ (2616 < k ∨ m < budget k) := by
  have h : m ≤ cap k-1 ↔ m < 125000 ∧ (2616 < k ∨ m < budget k) := by
    unfold cap
    split <;> omega
  unfold ceilingM
  split
  next a =>
    have u := Nat.mul_le_mul_right m a
    rw [h]
    constructor
    · intro q
      exact ⟨q.1,by nlinarith only [u,hk],q.2⟩
    exact fun q => ⟨q.1,q.2.2⟩
  next a =>
    rw [le_min_iff,h,Nat.le_div_iff_mul_le (by omega : 0 < k-625),
      Nat.mul_sub,mul_comm m k,show m*625=625*m by omega]
    omega

theorem mem_slice (hk : 5 ≤ k) : m ∈ slice k ↔ remaining k m := by
  rw [slice,mem_union,firstPart,secondPart,mem_Icc,mem_Icc]
  by_cases h : 18 ≤ m
  · rw [le_min_iff,ceiling_iff hk h]
    unfold remaining low high
    omega
  unfold remaining low high
  omega

theorem cap_small : (List.range 642).all (fun i => decide (i < 5 ∨ budget i ≤ 22900)) =
    true := by
  unfold budget
  decide +kernel

theorem limits (h : remaining k m) : k ≤ 5623 ∧ m ≤ 23602 ∧ k+m ≤ 24244 := by
  obtain ⟨_,_,hk,_,a,w,q⟩ := h
  have u : k ≤ 5623 := by
    by_contra! e
    have b : 704 ≤ m := by omega
    nlinarith only [e,b,w]
  by_cases e : k < 642
  · have s := cap_small
    simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at s
    have g := s k e
    omega
  have b : k+m ≤ 24244 := by
    by_contra! n
    have f : 642 ≤ m := by omega
    have p : 642 ≤ k := by omega
    nlinarith only [n,p,f,w]
  omega

theorem ends : remaining 5623 703 ∧ remaining 642 23602 := by
  unfold remaining budget
  decide +kernel

end Prophet58.Skew
