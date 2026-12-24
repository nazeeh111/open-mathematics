import Direct.TollFrame

/-! Track an arbitrary raw split inside one block of a monotone substitution. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {q : Fb J} {f : Fb I} {S : J → Finset I} {g : J → Fb I}
    {k : ℕ} {i : J} {r : I} {a b : Bool}

def modify (g : J → Fb I) (i : J) (r : I) (a : Bool) (j : J) : Fb I :=
  if j = i then atBit (g i) r a else g j

omit [Fintype I] [DecidableEq J] [Fintype J] in
theorem Frame.other (d : Frame S g q f k) (inside : r ∈ S i)
    (x : Input I) (a : Bool) {j : J} (ne : j ≠ i) : g j (Crown.pin x r a) = g j x :=
  pin_else (d.blocks.localize j) (d.blocks.separate i j (Ne.symm ne) r inside) x a

omit [Fintype I] [Fintype J] in
theorem Frame.change (d : Frame S g q f k) (inside : r ∈ S i)
    (alive : live (atBit (g i) r a)) :
    Frame S (modify g i r a) q (atBit f r a) k := by
  refine ⟨⟨?_,d.blocks.separate⟩,?_,?_,?_,d.up,d.one,d.small⟩
  · intro j
    by_cases ne : j = i
    · subst j
      simpa [modify] using sees_pin (d.blocks.localize i) r a
    simpa [modify,ne] using d.blocks.localize j
  · intro j
    by_cases ne : j = i
    · subst j; simpa [modify] using inc_at (d.risen i) r a
    simpa [modify,ne] using d.risen j
  · intro j
    by_cases ne : j = i
    · subst j; simpa [modify] using alive
    simpa [modify,ne] using d.on j
  intro x
  rw [atBit,d.law]
  apply congrArg q
  funext j
  by_cases ne : j = i
  · simp [ne,modify,atBit]
  simpa [modify,ne] using d.other inside x a ne

omit [Fintype I] [Fintype J] in
theorem Frame.collapse (d : Frame S g q f k) (inside : r ∈ S i)
    (flatBit : atBit (g i) r a = Crown.flat b) (top : atBit q i b (fun _ => true) = true) :
    Frame S g (atBit q i b) (atBit f r a) k := by
  refine ⟨d.blocks,d.risen,d.on,?_,inc_at d.up i b,top,d.small.limit i b⟩
  intro x
  rw [atBit,d.law,atBit]
  apply congrArg q
  funext j
  by_cases ne : j = i
  · subst j
    simpa [Crown.pin,atBit,Crown.flat] using congrFun flatBit x
  simpa [Crown.pin,ne] using d.other inside x a ne

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem Frame.pos_at (d : Frame S g q f k) (safe : atBit q i false ≠ Crown.flat false)
    (b : Bool) : atBit q i b (fun _ => true) = true := by
  cases b
  · by_contra bad
    apply safe
    funext x
    apply Bool.eq_false_iff.mpr
    intro good
    exact bad (inc_at d.up i false _ _ (by simp) good)
  exact d.slot_one _

end Direct.Toll
