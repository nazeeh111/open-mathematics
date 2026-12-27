import Direct.PilotBranch

/-! Any two-coordinate profile has uniform mean in quarter units. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

namespace Profiles

variable {I : Type} [DecidableEq I] [Fintype I]

def flip (i : I) : Equiv.Perm (I → Bool) where
  toFun x j := if j = i then !(x j) else x j
  invFun x j := if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

def count (f : (I → Bool) → Bool) := ∑ x, (f x).toNat

def mass (h : Bool → Bool → Bool) :=
  (h false false).toNat + (h false true).toNat +
  (h true false).toNat + (h true true).toNat

omit [Fintype I] [DecidableEq I] in
theorem small (h : Bool → Bool → Bool) : mass h ≤ 4 := by
  unfold mass
  cases h false false <;> cases h false true <;>
    cases h true false <;> cases h true true <;> decide

variable {i j : I} {f g : (I → Bool) → Bool} {h : Bool → Bool → Bool}

omit [Fintype I] in
theorem orbit (d : i ≠ j) (shape : ∀ x, f x = h (x i) (x j)) (x : I → Bool) :
    (f x).toNat + (f (flip i x)).toNat +
    (f (flip j x)).toNat + (f (flip i (flip j x))).toNat = mass h := by
  simp only [shape,flip,Equiv.coe_fn_mk,if_pos,ite_true,if_neg d,if_neg (Ne.symm d)]
  unfold mass
  cases x i <;> cases x j <;> simp only [Bool.not_false,Bool.not_true] <;> omega

theorem quarter (d : i ≠ j) (shape : ∀ x, f x = h (x i) (x j)) :
    4*count f = Fintype.card (I → Bool)*mass h := by
  let F := fun x => (f x).toNat
  have a := Equiv.sum_comp (flip i) F
  have b := Equiv.sum_comp (flip j) F
  have c := Equiv.sum_comp (flip j) (fun x => F (flip i x))
  have s : (∑ x, (F x + F (flip i x) + F (flip j x) + F (flip i (flip j x)))) =
      ∑ _x : I → Bool, mass h := sum_congr rfl (fun x _ => orbit d shape x)
  change (∑ x, F (flip i (flip j x))) = ∑ x, F (flip i x) at c
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,c,b,a,sum_const,
    card_univ,smul_eq_mul] at s
  change 4*(∑ x, F x) = _
  omega

theorem strict (below : ∀ x, f x ≤ g x) (neq : f ≠ g) : count f < count g := by
  have sep : ∃ x, f x ≠ g x := by
    by_contra! e
    exact neq (funext e)
  obtain ⟨x,hx⟩ := sep
  apply sum_lt_sum
  · intro y _
    have h := below y
    cases a : f y <;> cases b : g y <;> simp [a,b] at h ⊢
    exact (by decide : ¬ true ≤ false) h
  refine ⟨x,mem_univ _,?_⟩
  have h := below x
  cases a : f x <;> cases b : g x <;> simp [a,b] at h hx ⊢
  exact (by decide : ¬ true ≤ false) h
end Profiles

end Direct.Pilot
