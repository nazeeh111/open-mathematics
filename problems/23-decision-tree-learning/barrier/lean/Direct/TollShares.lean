import Direct.TollCarve
import Direct.TollTotal

/-! At any raw split, allocate each negative term without altering the positive capacity. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {q : Fb J} {f : Fb I} {S : J → Finset I} {g : J → Fb I}
    {k n m t : ℕ} {i : J} {a : Finset J → ℕ} {r : I} {b : Bool}

def valued (J : Type) [DecidableEq J] [Fintype J] (f : Fb I) (k n : ℕ) : Prop :=
  ∀ (S : J → Finset I) g q a t, Frame S g q f k → capacity q a t → value a q (costs g) ≤ t*n

def share (q : Fb J) (g : J → Fb I) (a : Finset J → ℕ) (i : J) (h : Fb I) :=
  U false h * through a q (costs g) i +
    if available h then around a q (costs g) i else 0

theorem Frame.share_le (d : Frame S g q f k) (inside : r ∈ S i)
    (safe : atBit q i false ≠ Crown.flat false)
    (bound : valued J (atBit f r b) k n) (cap : capacity q a t) :
    share q g a i (atBit (g i) r b) ≤ t*n := by
  by_cases p : live (atBit (g i) r b)
  · have est := bound _ _ _ _ _ (d.change inside p) cap
    have off : ∀ j, j ≠ i → costs (modify g i r b) j = costs g j :=
      fun j ne => by simp [costs,modify,ne]
    rw [carve a q i off] at est
    have hit := diagonal p (inc_at (d.risen i) r b) true
    have yes : available (atBit (g i) r b) = true := hit
    rw [share,if_pos yes]
    simpa only [costs,modify,if_true] using est
  obtain ⟨c,e⟩ := flat_of_dead p
  rw [e,share,U_flat]
  have step := d.collapse inside e (d.pos_at safe c)
  cases c
  · have z := bound _ _ _ _ _ step (cap.left i)
    simpa [available,Crown.flat] using (through_bound a q (costs g) i).trans z
  have u := bound _ _ _ _ _ step (cap.right i)
  simpa [available,Crown.flat] using (around_bound a q (costs g) i).trans u

theorem Frame.push (d : Frame S g q f k) (r : I) (i : J) (a : Finset J → ℕ) :
    value a q (costs g) ≤
      share q g a i (atBit (g i) r false) + share q g a i (atBit (g i) r true) := by
  have p := Nat.mul_le_mul_right (through a q (costs g) i) (U_step false (g i) r)
  rw [Nat.add_mul] at p
  rw [cut_price a q (costs g) i]
  unfold share
  change U false (g i) * _ + _ ≤ _
  rw [if_pos (present (g i) (d.on i) (d.risen i) r)]
  omega

theorem raw_split (inside : r ∈ S i) (safe : atBit q i false ≠ Crown.flat false)
    (lo : valued J (atBit f r false) k n) (hi : valued J (atBit f r true) k m)
    (d : Frame S g q f k) (cap : capacity q a t) :
    value a q (costs g) ≤ t*(n+m) := by
  rw [Nat.mul_add]
  exact (d.push r i a).trans
    (Nat.add_le_add (d.share_le inside safe lo cap) (d.share_le inside safe hi cap))

end Direct.Toll
