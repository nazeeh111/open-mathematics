import Direct.TollShares
import Direct.CrownReveal

/-! A mandatory slot exposes two restrictions and spends only the singleton price. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {q : Fb J} {f : Fb I} {S : J → Finset I} {g : J → Fb I}
    {k n t : ℕ} {i : J} {a : Finset J → ℕ}

omit [Fintype J] in
theorem Frame.sufficient (d : Frame S g q f k) (e : atBit q i false = Crown.flat false) :
    U false (g i) ≤ U false f := by
  have b := d.forced e
  have p := (d.lower e).full
  have v : slice f (S i) (fun _ => true) = g i := by
    funext x
    let y := fun _ : I => true
    have el : g i (splice (S i) x y) = g i x :=
      b.inner _ _ (by intro j hj;simp [splice,hj])
    change f (splice (S i) x y) = _
    rw [b.run,el]
    have eq := b.side (g i x) (splice (S i) x y) y
      (by intro j hj;simp [splice,(mem_sdiff.mp hj).2])
    rw [eq]
    cases g i x
    · rfl
    exact p
  rw [← v]
  exact U_slice _ _ _ _

omit [Fintype J] in
theorem Frame.remainder (d : Frame S g q f k) (e : atBit q i false = Crown.flat false) :
    U false (highPart q g i) ≤ U false f :=
  (d.forced e).U_answer (d.on i) true false

theorem debit_singleton (d : Frame S g q f (k+1)) (cap : capacity q a t)
    (e : atBit q i false = Crown.flat false)
    (main : U false (g i) ≤ n)
    (side : valued J (highPart q g i) k n) :
    value a q (costs g) ≤ t*n := by
  have lo := Nat.mul_le_mul main (through_forced a (costs g) e)
  have hi := (around_bound a q (costs g) i).trans
    (side _ _ _ _ _ (d.lower e) (cap.spend e))
  rw [cut_price a q (costs g) i]
  apply le_trans (Nat.add_le_add lo hi)
  rw [Nat.mul_comm n,← Nat.add_mul,Nat.add_sub_of_le (cap.singleton e d.one)]

theorem valued.raise (d : valued J f k n) {m : ℕ} (larger : n ≤ m) :
    valued J f k m :=
  fun S g q a t h cap => (d S g q a t h cap).trans (Nat.mul_le_mul_left _ larger)

theorem valued.dead (bad : ¬live f) : valued J f k n := by
  intro S g q a t d _
  have eq : zeros q = ∅ := by
    by_contra empty
    obtain ⟨N,hit⟩ := nonempty_iff_ne_empty.mpr empty
    have h : q (fun _ => false) = false := by
      have p := (mem_zeros.mp hit).1
      by_contra ne
      have u := d.up (fun _ => false) (bans N) (by simp) (Bool.eq_true_of_not_eq_false ne)
      rw [p] at u
      contradiction
    exact bad ⟨(fun _ => false),(fun _ => true),by rw [d.bottom,h,d.full]; decide⟩
  rw [value,eq,sum_empty]
  exact Nat.zero_le _

end Direct.Toll
