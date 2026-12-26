import GateCharge

/-! Interior phase within the second arm of a disjoint step. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

def containedPhase (r : Road) (i j : Nat) :=
  if r.lo i < r.lo j ∧ r.hi j < r.hi i then r.chart.side j else 0

def interiorPhase (r : Road) (i : Nat) := insideSum (r.containedPhase i) r.len
def travel (r : Road) (i : Nat) : Int := if r.wall i false < r.wall (i+1) false then 1 else -1

theorem phase_in (t : r.contains i j) : r.containedPhase i j = r.chart.side j := if_pos t
theorem phase_out (t : ¬r.contains i j) : r.containedPhase i j = 0 := if_neg t

theorem Good.travel_weight (g : r.Good) (l : i<r.len) :
    r.travel i * r.weight i= -r.chart.side (i+1) := by
  rw [g.side_drop l,Int.neg_neg]
  unfold travel weight
  split <;> simp

theorem Good.right_phase (g : r.Good) (l : i<r.len) (s : r.straight i)
    (u : j<r.len) (p : j%2=i%2) :
    r.containedPhase (i+1) j + r.containedPhase (i+1) (j+1) =
      -r.travel i * r.signal i j := by
  have b := (g.separated l).mp s
  by_cases v : j=i
  · subst j
    have w : ¬r.contains (i+1) i := by
      have t := g.order (i:=i) (by omega)
      unfold Below at b
      unfold contains
      omega
    rw [phase_out w,phase_out (show ¬r.contains (i+1) (i+1) by unfold contains;omega),
      signal_off (no_self r _),Int.mul_zero,Int.add_zero]
  by_cases t : r.transit i j
  · rw [signal_on t]
    rcases t.2 with ⟨x,y⟩|⟨x,y⟩
    · rw [phase_out (no_both b (g.order (by omega)) x),phase_in y,g.side_drop u,Int.zero_add]
      have e := g.align l u s x y
      unfold travel weight
      by_cases h : r.wall i false < r.wall (i+1) false <;> simp [e,h]
    rw [phase_in y,phase_out (no_both b (g.order u) x),Int.add_zero]
    have e := g.anti l u s x y
    unfold travel weight
    by_cases h : r.wall i false < r.wall (i+1) false <;> simp [e,h]
  have h := g.uniform l u s p.symm ⟨v,t⟩ (a:=i+1) (.inr rfl)
  rw [signal_off t,Int.mul_zero]
  by_cases m : r.contains (i+1) j
  · rw [phase_in m,phase_in (h.mp m),g.side_drop u];omega
  rw [phase_out m,phase_out (mt h.mpr m),Int.add_zero]

theorem Core.phase (c : r.Core) (l : i+1<r.len) (s : r.straight i) :
    r.interiorPhase (i+1) = if r.dir (i+1) then -r.chart.side (i+1) else 0 := by
  have b : i<r.len := by omega
  have t : r.interiorPhase (i+1) =
      total (fun j => -r.travel i * r.signal i j) r.len := by
    apply inside_pair (i:=i) (f:=r.containedPhase (i+1))
      (g:=fun j => -r.travel i * r.signal i j) c.odd
    · intro j u p
      exact c.good.right_phase b s u p
    · intro k _ p
      rw [signal_off (show ¬r.transit i k from fun w => p w.1.symm),Int.mul_zero]
    intro p
    have h := c.right_ends l s p
    by_cases f : r.contains (i+1) 0
    · rw [phase_in f,phase_in (h.mp f),c.side_end];omega
    rw [phase_out f,phase_out (mt h.mpr f),Int.add_zero]
  rw [t,total_scale,(c.active _ b s).2,← s]
  split
  · rw [Int.neg_mul_neg,c.good.travel_weight b]
  rw [Int.mul_zero]

end Morgan.Bank.Road
