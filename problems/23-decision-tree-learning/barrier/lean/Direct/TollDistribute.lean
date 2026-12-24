import Direct.TollBranch
import Direct.TollFactor

/-! Each term through the split slot uses its directional cost. Every other term survives in at least one branch. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {q : Fb J} {f : Fb I} {S : J → Finset I} {g : J → Fb I}
    {k n : ℕ} {i : J} {r : I} {a : Bool}

def available (h : Fb I) := h (fun _ => true)
def delta (q : Fb J) (g : J → Fb I) (i : J) (h : Fb I) :=
  U false h * pass q (costs g) i +
    if available h then omitSlot q (costs g) i else 0

theorem Frame.piece (d : Frame S g q f k) (inside : r ∈ S i)
    (safe : atBit q i false ≠ Crown.flat false)
    (bound : bounded J (atBit f r a) k n) :
    delta q g i (atBit (g i) r a) ≤ 2*k*n := by
  by_cases p : live (atBit (g i) r a)
  · have est := bound _ _ _ (d.change inside p)
    have off : ∀ j, j ≠ i → costs (modify g i r a) j = costs g j :=
      fun j ne => by simp [costs,modify,ne]
    rw [decompose q i off] at est
    have hit := diagonal p (inc_at (d.risen i) r a) true
    have yes : available (atBit (g i) r a) = true := hit
    rw [delta,if_pos yes]
    simpa only [costs,modify,if_true] using est
  obtain ⟨b,e⟩ := flat_of_dead p
  have paid := bound _ _ _ (d.collapse inside e (d.pos_at safe b))
  rw [e,delta,U_flat]
  cases b
  · simpa [available,Crown.flat] using (pass_bound q (costs g) i).trans paid
  simpa [available,Crown.flat] using (omit_bound q (costs g) i).trans paid

omit [Fintype I] in
theorem present (h : Fb I) (p : live h) (u : increasing h) (r : I) :
    available (atBit h r true) = true := by
  unfold available atBit
  rw [show Crown.pin (fun _ : I => true) r true = (fun _ => true) from pin_self _ _]
  exact diagonal p u true

theorem Frame.distribute (d : Frame S g q f k) (r : I) (i : J) :
    budget q (costs g) ≤
      delta q g i (atBit (g i) r false) + delta q g i (atBit (g i) r true) := by
  have p := Nat.mul_le_mul_right (pass q (costs g) i) (U_step false (g i) r)
  rw [Nat.add_mul] at p
  rw [parts q (costs g) i]
  unfold delta
  change U false (g i) * _ + _ ≤ _
  rw [if_pos (present (g i) (d.on i) (d.risen i) r)]
  omega

end Direct.Toll
