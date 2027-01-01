import FrameCompiler

/-!
# Both encodings on one tape

The raw word has no fields. The other language consists of the actual
codes for valid positive-width pairs that fold. Strings outside the
encoding's range are no instances. A separate Lean 4.37 check identifies
the encoder with that of the joint multitape theorem.

For hardness, compose two bounded printers *before* compiling them.
For membership, verify against the decoded word, retaining the original
certificate. The decoded word is no longer than the input. Soundness
of verification holds for every certificate length.
-/
namespace MapFormats
open ThreeRows ThreeRows.Bounded ThreeRows.Bounded.Bits ThreeRows.Bounded.Tableau
open ThreeRows.Bounded.Tableau.TapeMachine ThreeRows.Rectangles TwoRows

theorem interreduce {h : Nat} (p : 2≤h) :
    ManyOne (paperLanguage h) (framed h) ∧ ManyOne (framed h) (paperLanguage h) :=
  ⟨⟨writeFrame h,(conversions h).1.prints,fun w => (write_iff h w).symm⟩,
   ⟨readFrame h,(conversions h).2.prints,fun z => (read_iff p z).symm⟩⟩

theorem framed_two : Deterministic (framed 2) :=
  preimage (conversions 2).2 finite_classification.1 (fun z => (read_iff (Nat.le_refl 2) z).symm)

theorem framed_three_mem : Nondeterministic (framed 3) := by
  obtain ⟨c,_,hc⟩ := Bits.verifier
  obtain ⟨d,hd⟩ := (read_access 3).code c
  let a := (Poly.const 2).mul .id
  obtain ⟨m,p,ok⟩ := verifier_machine (a.mul a) d
  refine ⟨m,p,fun z => ?_⟩
  have e (v : Word) : d.val (initial (tape z v)) =
      c.val (initial (tape (readFrame 3 z) v)) := hd (z,v) _
  rw [← ok,← read_iff (by decide : 2≤3),physical_input,height_three,physical_eq]
  change accepts (labels (readFrame 3 z)) ↔ _
  constructor
  · intro good
    obtain ⟨v,hv,t⟩ := (hc _).2.mp good
    refine ⟨v,?_,(e v).trans t⟩
    rw [Nat.pow_two] at hv
    have size := Nat.mul_le_mul_left 2 (read_shorter 3 z)
    exact Nat.le_trans hv (Nat.mul_le_mul size size)
  rintro ⟨v,_,t⟩
  rw [e] at t
  exact (Witness.verify_iff _).mpr ⟨_,((hc _).1 v).2.mp t⟩

theorem framed_three : NPComplete (framed 3) := by
  refine ⟨framed_three_mem,fun L d => ?_⟩
  obtain ⟨p,_,r⟩ := all_machines d
  refine ⟨_,(write_after 3 p).produces.prints,fun w => ?_⟩
  rw [write_iff,physical_input,height_three,physical_eq]
  exact (r w).2.2.2

theorem framed_collapse :
    Deterministic (framed 3) ↔ ∀ L, Deterministic L ↔ Nondeterministic L := by
  constructor
  · intro d
    apply finite_classification.2.2.mp
    exact preimage (conversions 3).1 d (fun w => (write_iff 3 w).symm)
  exact fun h => (h _).mpr framed_three_mem

/-- One model, two bit encodings. This compares the map languages
    directly. It needs no simulation theorem between machine libraries. -/
theorem both_encodings :
    (Deterministic (paperLanguage 2) ∧ NPComplete (paperLanguage 3)) ∧
    (Deterministic (framed 2) ∧ NPComplete (framed 3)) ∧
    (∀ h, 2≤h → ManyOne (paperLanguage h) (framed h) ∧
      ManyOne (framed h) (paperLanguage h)) ∧
    ∀ z, (Morgan.Chart.RAM.parser.timed (readFrame 2 z)).value=true ↔ framed 2 z :=
  ⟨⟨finite_classification.1,finite_classification.2.1⟩,⟨framed_two,framed_three⟩,
    fun _ => interreduce,fun z => by
      rw [same_decision,finite_decision,read_iff (Nat.le_refl 2)]⟩

#print axioms interreduce
#print axioms framed_two
#print axioms framed_three
#print axioms framed_collapse
#print axioms both_encodings
end MapFormats
