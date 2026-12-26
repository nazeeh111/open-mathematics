import Direct.TollMerge

/-! A raw probe cannot diminish the sum of cherries across disjoint selected functions, except at a last test. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
    {S : J → Finset I} {g : J → Fb I} {A : Finset J} {r : I} {j : J}

omit [Fintype I] [DecidableEq J] in
theorem Independent.fixed (b : Independent S g) (r : I) (c : Bool) :
    Independent S (fun i => atBit (g i) r c) := by
  refine ⟨?_,b.separate⟩
  intro i x y same
  apply b.localize i
  intro t h
  by_cases ne : t = r <;> simp [Crown.pin,ne,same t h]

omit [Fintype I] [DecidableEq J] in
theorem Independent.unchanged (b : Independent S g) (absent : r ∉ S j) (c : Bool) :
    atBit (g j) r c = g j :=
  funext (fun x => Crown.pin_else (b.localize j) absent x c)

def sumAt (g : J → Fb I) (A : Finset J) (r : I) (c : Bool) :=
  ∑ i ∈ A, V (atBit (g i) r c)

theorem Independent.rest (b : Independent S g) (inside : r ∈ S j)
    (A : Finset J) (c : Bool) :
    sumAt g (A.erase j) r c = ∑ i ∈ A.erase j, V (g i) := by
  refine sum_congr rfl fun i h => ?_
  have ne := (mem_erase.mp h).1
  rw [b.unchanged (b.separate j i (Ne.symm ne) r inside)]

theorem Independent.split (b : Independent S g) (A : Finset J) (r : I) :
    (∑ i ∈ A, V (g i)) ≤ max 1 (sumAt g A r false + sumAt g A r true) := by
  by_cases hit : ∃ j ∈ A, r ∈ S j
  · obtain ⟨i,mem,test⟩ := hit
    have pay := V_step (g i) r
    have left := b.rest test A false
    have right := b.rest test A true
    unfold sumAt at *
    rw [← add_sum_erase A (fun j => V (g j)) mem,
        ← add_sum_erase A (fun j => V (atBit (g j) r false)) mem,
        ← add_sum_erase A (fun j => V (atBit (g j) r true)) mem,
        left,right]
    omega
  have same : sumAt g A r false = ∑ i ∈ A, V (g i) := by
    refine sum_congr rfl fun i h => ?_
    rw [b.unchanged (fun u => hit ⟨i,h,u⟩)]
  omega

end Direct.Toll
