import SiblingCharge
import PulseSlope

/-! The odd boundary levels on the two sides of a run either agree or increase by two. Choose a member with smallest lower rank so that its own run contributes no strict ancestor. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

def peg (r : Road) (i : Nat) : Pulse := ⟨r.level i,r.read i (i+1)⟩

theorem peg_before (r : Road) (i : Nat) :
    (r.peg i).before=r.level i+r.lid i := by
  simp [peg,Pulse.before,Pulse.width,lid,grade_pos]

theorem peg_after (r : Road) (i : Nat) :
    (r.peg i).after=r.level i-r.lid i := by
  simp [peg,Pulse.after,Pulse.width,lid,grade_pos]

theorem start_peg (r : Road) : (r.peg 0).before=1 := by
  rw [peg_before,level,letters,show turn []=0 from rfl,Int.add_zero]
  have := lid_base r 0
  omega

theorem Core.last_peg (c : r.Core) : (r.peg (r.len-1)).after=1 := by
  have h := c.active.leave (show r.len-1<r.len by have := c.bound;omega) c.ends.2
  rw [Nat.sub_add_cancel c.ends.1,wind_end (show r.len-1<r.len by have := c.bound;omega)] at h
  rw [peg_after,h]
  have := lid_base r (r.len-1)
  omega

def successive (r : Road) (i j : Nat) :=
  i<j ∧ j<r.len ∧ r.straight i ∧ r.straight j ∧ r.InRun (i+1) j

theorem successive.within (e : r.successive i j) (l : i<k) (u : k≤j) : r.InRun (i+1) k := by
  intro m b p
  have t := e.2.2.2.2 m b p
  omega

theorem roof_column (r : Road) (e : i<j) :
    ∃ k, i<k ∧ k≤j ∧ total (r.around k) (j+1)=total (r.around k) (i+1) := by
  obtain ⟨y,b,t⟩ := minimum (fun x => r.lo (i+1+x)) (by omega : 0<j-i)
  let k := i+1+y
  refine ⟨k,by unfold k;omega,by unfold k;omega,?_⟩
  have q (z : Nat) (l : i<z) (u : z≤j) : r.around k z=0 := by
    have a := t (z-(i+1)) (by omega)
    rw [Nat.add_sub_of_le (by omega : i+1≤z)] at a
    exact off_shadow (fun h => Nat.not_lt_of_le a h.1)
  suffices ∀ n, i<n → n≤j+1 → total (r.around k) n=total (r.around k) (i+1) from
    this _ (by omega) (by omega)
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro l u
    by_cases x : n=i
    · rw [x]
    rw [total_step,q n (by omega) (by omega),ih (by omega) (by omega),Int.add_zero]

theorem Core.stairs (c : r.Core) (e : r.successive i j) :
    (r.peg j).before=(r.peg i).after ∨ (r.peg j).before=(r.peg i).after+2 := by
  obtain ⟨k,l,u,b⟩ := roof_column r e.1
  have v := e.2.1
  have a := e.2.2.1
  have d := e.2.2.2.1
  have f := e.within l u
  have g := f.symm.trans e.2.2.2.2
  have t := c.index_eq (by omega : i<r.len) a (by omega : k≤r.len)
  have z := c.index_eq v d (by omega : k≤r.len)
  rw [traceAt,if_neg (by omega : ¬k≤i),← f.move_wind c.good (by omega) (by omega) _ (by omega) a] at t
  rw [traceAt,if_pos u,b,g.move_wind c.good (by omega) (by omega) _ v d] at z
  rw [peg_before,peg_after,c.active.leave (by omega) a,c.active.enter v d]
  have := lid_base r i
  have := lid_base r j
  have h : r.lid k=0 ∨ r.lid k=1 := by unfold lid;split <;> simp
  omega

#print axioms Core.stairs

end Morgan.Bank.Road
