import VisitTotals
import MaskBranch
import MaskEnds

/-! The partial signed count of a child-to-child visit is equal
at the two ends of the entire physical path. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m x y : Nat}

theorem Roof.factors_zero (_h : r.Roof p m) (w : ¬r.transit p k) :
    r.combination (r.terminalFactor p) k=0 := by
  unfold combination
  apply total_nil
  intro i _
  change r.terminalFactor p i * r.signal i k = 0
  by_cases a : r.Direct p i
  · rw [signal_off (show ¬r.transit i k from fun t => w (a.1.trans t)),Int.mul_zero]
  rw [factor_off a,Int.zero_mul]

theorem Roof.factors_one (h : r.Roof p m) (c : r.Core)
    (l : k<r.len) (w : r.transit p k) (n : ¬r.Direct p k) :
    r.shiftTerm 0 r.len k+r.shiftTerm 0 r.len (k+1) =
      r.combination (r.terminalFactor p) k := by
  obtain ⟨i,b,d,e⟩ := c.good.first_branch l w
  have z := e.resolve_left (by rintro rfl;contradiction)
  rw [combination,total_one b]
  · exact h.branch_value c b d l z
  intro j u v
  by_cases a : r.Direct p j
  · have a1 : ¬r.transit j k := fun t => v
      (c.good.branch_unique h.within h.pulse l u b a d (.inr t) e)
    rw [signal_off a1,Int.mul_zero]
  rw [factor_off a,Int.zero_mul]

theorem InsidePass.closed_track (v : r.InsidePass p m i j) (t : r.Twig p)
    (c : r.Core) (a : limb p m) : r.track i j 0 = r.track i j r.len := by
  obtain ⟨l,u⟩ := v.internal t c
  obtain ⟨x,y,h,b⟩ := c.terminal_arm
  have g := v.lt
  have s := t.leaves i (by omega) v.into
  have z := t.leaves j v.last v.out
  suffices r.track i j 0-r.track i j r.len=0 by omega
  rw [track_step]
  apply stretch_weighted (g:=r.combination (r.terminalFactor x)) v.lt v.page
  · intro k l1 l2 page
    by_cases w : r.transit x k
    · apply h.factors_one c (by omega) w
      intro d
      have := b.outside c s z l u (by omega) d
      omega
    rw [h.factors_zero w]
    have n := b.location c s z l u
    exact h.no_separation c (by omega) (by omega) page ⟨by omega,w⟩
  · intro k _ _ d
    exact h.factors_zero (fun w => d (w.1.symm.trans h.even))
  · apply (v.equal t c a).combine v.lt
    intro k o e
    have w : r.Direct x k := Classical.byContradiction fun n => e (factor_off n)
    exact ⟨c.good.child h.within o h.pulse w.1.2,b.outside c s z l u o w⟩
  intro e
  rw [shift_mask,shift_mask,v.mask_eq t c a e,v.color c.good,Int.neg_mul]
  omega

#print axioms InsidePass.closed_track
end Morgan.Bank.Road
