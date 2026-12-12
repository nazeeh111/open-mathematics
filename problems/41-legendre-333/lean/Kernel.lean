import Legendre

namespace Legendre

open Finset

/-- The sum of the three products on a three-cycle is at least -1. -/
theorem threeProducts {x y z : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hz : z = 1 ∨ z = -1) : -1 ≤ x*y + y*z + z*x := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl <;> norm_num

def p3 : ZMod 333 →+ ZMod 3 := modThree.comp p111

theorem p3onto : Function.Surjective p3 := ontoThree.comp onto111

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem step112 : ∀ i : ZMod 333, p3 i ≠ 0 →
    (112*i = i+111 ∨ 112*(112*i) = i+111) := by decide

theorem shift_identity (b : ZMod 333 → ℤ) (s : ZMod 333) :
    (∑ i, b (i+s) * b (i+s+111)) = corr b 111 :=
  Equiv.sum_comp (Equiv.addRight s) (fun i => b i * b (i+111))

theorem shift_sum (a b : ZMod 333 → ℤ) :
    (∑ i, (3*(a i*a (i+111)) + (b i*b (i+111) + b (i+111)*b (i+111+111) +
        b (i+222)*b i))) = 3*(corr a 111 + corr b 111) := by
  have last : ∀ i : ZMod 333, i+222+111 = i := fun i =>
    (add_assoc i 222 111).trans (by rw [show (222:ZMod 333)+111=0 by decide, add_zero])
  have h2 := shift_identity b 222
  simp only [last] at h2
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, shift_identity, h2]
  change 3*corr a 111 + (corr b 111 + corr b 111 + corr b 111) = _
  ring

/-- No invariance of the partner is required. -/
theorem no112 {a b : ZMod 333 → ℤ} (h : IsPair a b)
    (ha : ∀ i, a (112*i) = a i) : False := by
  have pt : ∀ i : ZMod 333, (2:ℤ) - (if p3 i = 0 then 6 else 0) ≤
      3*(a i*a (i+111)) + (b i*b (i+111) + b (i+111)*b (i+111+111) +
        b (i+222)*b i) := by
    intro i
    have q := threeProducts (h.1 i).2 (h.1 (i+111)).2 (h.1 (i+222)).2
    rw [add_assoc i 111 111, show (111:ZMod 333)+111=222 by decide]
    split
    · rcases (h.1 i).1 with e|e <;> rcases (h.1 (i+111)).1 with f|f <;>
        rw [e,f] <;> linarith
    · rename_i ne
      have eq : a (i+111) = a i :=
        (step112 i ne).elim (fun e => e ▸ ha i) (fun e => e ▸ (ha (112*i)).trans (ha i))
      rw [eq]
      rcases (h.1 i).1 with e|e <;> rw [e] <;> linarith
  have tot := sum_le_sum (s := (univ : Finset (ZMod 333))) (fun i _ => pt i)
  have fib := fibers p3 p3onto 111 (by simp [ZMod.card]) 0
  rw [shift_sum, h.2.2.2 111 (by decide), sum_sub_distrib] at tot
  simp [← sum_filter, fib, ZMod.card] at tot

end Legendre
