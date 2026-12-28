import EndpointRows

/-! The charge inside two equal marks of opposite directions is the charge of the whole block. Either can be computed before finding a matching. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


/-- The height change between straight steps includes neither end turn. -/
theorem section_rise (r : Road) (o : i≤j) (t : r.straight j) :
    turn (r.sectionAt i (j+1)).word = r.level j - r.level i := by
  have h : r.level (j+1) = r.level i + turn (r.letters i (j+1-i)) := by
    conv => lhs; rw [show j+1=i+(j+1-i) by omega]
    rw [rest_level,rest_letters,Nat.add_zero]
  rw [level_step,mark_zero ((is_pulse r _).mpr t)] at h
  rw [section_lets]
  omega

theorem section_flow (r : Road) (l : i<j) (u : r.straight i)
    (v : r.dir i ≠ r.dir j) (s : r.read i (i+1) = r.read j (j+1)) :
    flow ((r.sectionAt i (j+1)).dir 0) (r.sectionAt i (j+1)).word =
      energy (marks (r.level (i+1)) (r.letters (i+1) (j-(i+1)))) := by
  have mid := middle_word r l
  have z := (mark_track (r.sectionAt (i+1) j).marks_word (r.level (i+1))).energy_eq
  rw [section_lets,grade_pos] at z
  rw [← z,section_lets]
  have t := (is_pulse r i).mpr u
  have f : DiskWords.run (r.dir (i+1)) (r.letters (i+1) (j-(i+1))) = r.dir j := by
    rw [letters_run,Nat.add_sub_of_le l]
  change flow (r.dir i) _ = _
  rw [mid,← s,flow,DiskWords.step,if_pos t,flow_app,flow,flow]
  have d : r.dir i=r.dir (i+1) := u
  rw [← d] at f
  rw [f,← d]
  cases x : r.dir i <;> cases y : r.dir j <;>
    simp [x,y,DiskWords.unit,t] at v ⊢ <;> omega


end Morgan.Bank.Road
