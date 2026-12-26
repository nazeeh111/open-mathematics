import Direct.TollParts
import Direct.TollWire
import Direct.TollShort

/-! A monotone composition on a common raw cube, permitting inactive gate slots. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {q : Fb J} {f : Fb I} {S : J → Finset I} {g : J → Fb I}
    {k : ℕ} {i : J}

def costs (g : J → Fb I) := fun j => U false (g j)

structure Frame (S : J → Finset I) (g : J → Fb I) (q : Fb J)
    (f : Fb I) (k : ℕ) : Prop where
  blocks : Independent S g
  risen : ∀ j, increasing (g j)
  on : ∀ j, live (g j)
  law : ∀ x, f x = q (fun j => g j x)
  up : increasing q
  one : q (fun _ => true) = true
  small : short q k

omit [Fintype I] in
theorem inc_at (inc : increasing f) (i : I) (b : Bool) : increasing (atBit f i b) := by
  intro x y xy
  apply inc
  intro j
  by_cases e : j = i
  · simp [Crown.pin,e]
  simpa [Crown.pin,e] using (xy j)

omit [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] in
theorem Frame.full (d : Frame S g q f k) : f (fun _ => true) = true := by
  rw [d.law]
  have h : (fun j => g j (fun _ => true)) = (fun _ => true) :=
    funext fun j => diagonal (d.on j) (d.risen j) true
  rw [h,d.one]

omit [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] in
theorem Frame.bottom (d : Frame S g q f k) : f (fun _ => false) = q (fun _ => false) := by
  rw [d.law]
  have h : (fun j => g j (fun _ => false)) = (fun _ => false) :=
    funext fun j => diagonal (d.on j) (d.risen j) false
  rw [h]

theorem Frame.dead (d : Frame S g q f k) (no : ¬live f) :
    budget q (costs g) = 0 := by
  have h : q (fun _ => false) = true := by
    rw [← d.bottom]
    obtain ⟨v,e⟩ := flat_of_dead no
    have hit := d.full
    rw [e] at hit ⊢
    exact hit
  have p : zeros q = ∅ := by
    ext A
    simp only [mem_zeros]
    have z := d.up _ (bans A) (by simp) h
    simp [negative,z]
  rw [budget,p,sum_empty]

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem Frame.slot_one (d : Frame S g q f k) (i : J) :
    atBit q i true (fun _ => true) = true := by
  have h : Crown.pin (fun _ : J => true) i true = (fun _ => true) := pin_self _ _
  rw [atBit,h,d.one]

end Direct.Toll
