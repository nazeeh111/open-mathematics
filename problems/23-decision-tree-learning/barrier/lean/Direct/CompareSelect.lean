import Direct.CompareTerm

/-! Compression of a whole chain prefix by a known global certificate. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

/-- A terminal prefix, with all exterior bits fixed, reduced to a
global minterm in its output polarity. Dropping its last pin j fails. -/
structure Trace (f : Labels I) (K : Bool → ListOf I) (b : Bool)
    (C X : Finset I) (j : I) : Prop where
  seen : C ∈ K b
  term : minimal f b C
  below : C ⊆ X
  loses : ¬ phase f b (X.erase j)

theorem final_pin {f : Labels I} {K : Bool → ListOf I} {b : Bool}
    {C X : Finset I} {j : I} (e : Trace f K b C X j) (up : Monotone f) : j ∈ C := by
  by_contra no
  apply e.loses
  have sel : C ⊆ X.erase j := by
    intro i hi
    exact mem_erase.mpr ⟨fun h => no (h ▸ hi),e.below hi⟩
  exact phase_mono up b sel e.term.1

theorem earlier {f : Labels I} {K : Bool → ListOf I} {b : Bool}
    {C X : Finset I} {i j : I} (e : Trace f K b C X j) (up : Monotone f)
    (ok : closed (phase f b) (K b)) (le : listTest (K b) i j)
    (yes : i ∈ X) : i ∈ C := by
  by_contra no
  have jC := final_pin e up
  have diff : i ≠ j := fun h => no (h.symm ▸ jC)
  have contained : insert i (C.erase j) ⊆ X.erase j := by
    intro x hx
    rcases mem_insert.mp hx with eq|mem
    · subst x
      exact mem_erase.mpr ⟨diff,yes⟩
    exact mem_erase.mpr ⟨(mem_erase.mp mem).1,e.below (mem_erase.mp mem).2⟩
  exact e.loses (phase_mono up b contained
    (generated_sound ok (phase_mono up b) (le C e.seen jC no)))

/-- Any two (possibly very different) exterior contexts giving this
same known signed minterm have compatible answer patterns on the chain. -/
theorem common_pin {f : Labels I} {K : Bool → ListOf I} {b : Bool}
    {C X Y : Finset I} {i j k : I} (a : Trace f K b C X j) (v : Trace f K b C Y k)
    (up : Monotone f) (ok : closed (phase f b) (K b))
    (left : observed K i j) (right : observed K i k) :
    i ∈ X ↔ i ∈ Y :=
  ⟨fun x => v.below (earlier a up ok (left b) x),fun y => a.below (earlier v up ok (right b) y)⟩

theorem cross_pin {f : Labels I} {K : Bool → ListOf I} {b : Bool}
    {C X Y : Finset I} {i j k : I} (a : Trace f K b C X j) (v : Trace f K b C Y k)
    (up : Monotone f) (ok : closed (phase f b) (K b))
    (left : observed K i j) (right : observed K i k) :
    favorable b X i = favorable b Y i := by
  simp only [favorable,common_pin a v up ok left right]

end Direct.Compare
