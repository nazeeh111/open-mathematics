import BoxCheckData

namespace Tangrams.Certificate
open Upper Boxes
open ConcreteWindow17 (code)

theorem case_reject (a b : Fin 17) (distinct : a ≠ b) (interior : Bool)
    (cert : Certified a b interior) (c : Nat × Nat)
    (mem : c ∈ ConcreteRange.intervals a b interior)
    (special : Exceptional.flag a b c.1 c.2 = true →
      ¬ PairedFactor (ReadWindow code a b 0) c.1 c.2) :
    ¬ PairedFactor (ReadWindow code a b c.1) 0 c.2 := by
  obtain ⟨t, good⟩ := cert
  obtain ⟨validated, covers⟩ := Bool.and_eq_true_iff.mp good
  have hc := List.all_eq_true.mp covers c mem
  have hl := (ConcreteRange.mem_bounds mem).2.2
  intro localPaired
  exact tree_reject validated hc
    (probe_catches MaskIndexConcrete.rowsFit MaskIndexConcrete.digits
      MaskIndexConcrete.indexSound RepeatFilter17.phase_buckets a b distinct hl)
    special (Trace.to_join localPaired)
theorem local_from_rows
    (exceptional : ∀ {a b : Fin 17} {s n : Nat}, Exceptional.flag a b s n = true →
      ¬ PairedFactor (ReadWindow code a b 0) s n)
    (interiors : ∀ a, Certified a (nextLetter a) true)
    (crossings : ∀ a b, a ≠ b → Certified a b false) :
    LocalAvoidance code := by
  apply ConcreteRange.local_of_checks nextLetter
  · intro a c hc
    exact case_reject a (nextLetter a) (distinct_next a) true (interiors a) c hc exceptional
  · intro a b distinct c hc
    exact case_reject a b distinct false (crossings a b distinct) c hc exceptional

end Tangrams.Certificate
