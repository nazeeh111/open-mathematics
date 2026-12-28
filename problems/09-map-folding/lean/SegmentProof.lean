import BlockSupport
import BlockActivity

/-! A partition certificate for an entire sequence of straight steps.
An active piece need not be closed under descent. A negative step
can be left for later. These reductions do not change the ranks. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


theorem Residual.support_block (d : r.Residual) (l : i ≤ j) (h : j ≤ r.len)
    (s : j-i < r.len) (u : r.UniformCuts i j) :
    r.SegmentSupport i j := by
  exact .of_paper (d.shorter _ s (d.good.sectionAt (Nat.le_trans l h) h)
    ((d.active.block_iff h).mpr u))

theorem Residual.gate_interior (d : r.Residual) (p : r.dir 0=true) :
    ¬r.SegmentSupport 1 (r.len-1) := by
  intro w
  have c : r.Gate := ⟨d.toCore,p⟩
  apply d.noSupport
  have a := (is_pulse r 0).mpr c.first
  have h : r.level 1 = r.base 0 := by
    rw [level_step r 0, mark_zero a,level,letters,show turn []=0 from rfl]
    omega
  rw [SegmentSupport, h] at w
  have f := (mark_track r.central.marks_word (r.central.base 0)).energy_eq
  rw [base_pos,c.central_flow,c.central_base] at f
  rw [← section_lets] at w
  change Supports (marks (r.base 0) r.central.word) at w
  rw [c.frame,marks,if_pos a,marks_app,c.central_turn,marks,if_pos a,marks]
  exact Supports.bind a rfl rfl f.symm w

/-- This is a purely combinatorial cover. A gap with no straight step
is allowed. An interval must be shorter than the original path. -/
inductive CoverByBlocks (r : Road) : Nat → Nat → Prop where
  | empty (i : Nat) : CoverByBlocks r i i
  | loose (i : Nat) (s : r.straight i → r.dir i=false) : CoverByBlocks r i (i+1)
  | block {i j : Nat} (l : i ≤ j) (h : j ≤ r.len) (s : j-i < r.len)
      (v : r.UniformCuts i j) : CoverByBlocks r i j
  | join {i j k : Nat} :
      CoverByBlocks r i j → CoverByBlocks r j k → CoverByBlocks r i k

theorem CoverByBlocks.support (v : r.CoverByBlocks i j) (d : r.Residual) :
    i ≤ j ∧ r.SegmentSupport i j := by
  induction v with
  | empty i => exact ⟨Nat.le_refl _,.empty r i⟩
  | loose i s => exact ⟨Nat.le_succ _,.loose s⟩
  | block l h s v => exact ⟨l,d.support_block l h s v⟩
  | join _ _ a b => exact ⟨Nat.le_trans a.1 b.1,a.2.join b.2 a.1 b.1⟩

theorem Residual.no_cover (d : r.Residual) :
    ¬ r.CoverByBlocks 0 r.len ∧
    (r.dir 0=true → ¬ r.CoverByBlocks 1 (r.len-1)) :=
  ⟨fun v => d.no_segments (v.support d).2,
    fun p v => d.gate_interior p (v.support d).2⟩

#print axioms Residual.no_cover
end Morgan.Bank.Road
