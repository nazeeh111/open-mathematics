import BitDirections
import Evaluator
import CompassSound

namespace Morgan.Packed
open Comb ThreeRows.Bounded.Bits ThreeRows.Rectangles

theorem meaning (w : Word) (h : Boundary.marked w) :
    0 < columns w ∧ w.size = 3*columns w - 2 ∧
      (∀ i, i+1 < columns w → vertex w i = 1) ∧
      ∃ k, Anchor (strip w) k ∧ Sweep.Accept (layout (strip w) k) 0 (strip w).len 0 := by
  obtain ⟨a,_,h0⟩ := proof_step ((root w).mp h)
  have raw : Rows (UpTo (data w).v.n (Proof w)) ((data w).req 0 a) := h0
  obtain ⟨anc,len,checks,all⟩ := initial_ok (data w) raw
  let n := columns w
  have ck : a < 2*n := by
    have t : a < (strip w).period := anc.index
    rwa [strip_len] at t
  refine ⟨anc.pos,len,?_,a,anc,?_⟩
  · intro i hi
    obtain ⟨j,_,v⟩ := proof_step (checks i hi)
    change Rows _ ((data w).req (i+1) j) at v
    rw [check_query (data w) _ _ (Nat.zero_lt_succ _) hi,row_blank] at v
    exact v
  change Proof w (addr n a 0 (width n) (width n)) at all
  have h1 := derivation_induction w (Abides (data w)) (abide_step (data w)) _ all
  have small : Small n a 0 (width n) (width n) :=
    ⟨ck,Nat.zero_le _,Nat.le_refl _,by unfold base; omega⟩
  have t := h1 a 0 (width n) (width n) anc small rfl
  rw [show (strip w).len = width n by unfold Strip.len width; rw [strip_len],← center n]
  exact t

#print axioms meaning
theorem sound (w : Word) (h : Boundary.marked w) : atHeight 2 w := by
  obtain ⟨n,len,ok,k,anc,a⟩ := meaning w h
  rw [at_two]
  exact ⟨n,len,Comb.sound (agreement n len ok) anc a⟩

#print axioms sound
end Morgan.Packed
