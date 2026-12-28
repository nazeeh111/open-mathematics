import Direct.ControlsTail

/-! Independent consumer of the disjoint certificate and row counts. -/

open Finset Direct.Controls
open scoped Classical
noncomputable section
namespace CheckControls
variable {I J : Type} [Fintype I] [Fintype J] {w t b : ℕ} {f : Finset I → Prop}

theorem family (inc : Monotone f) (short : Short f w) (pos : ∃ Z, f Z)
    (small : 2^(w*t) * (positives f).card < 2^Fintype.card I) :
    ∃ F : Finset (Finset I), F.card = t ∧ Packing f w ∅ F :=
  from_count inc short pos small

theorem forced (inc : Monotone f) (short : Short f w) (pos : ∃ Z, f Z)
    (small : 2^(w*t) * (positives f).card < 2^Fintype.card I) :
    ∃ F : Finset (Finset I), F.card = t ∧ Packing f w ∅ F ∧
      ∀ (Z Y : J → Finset I), (∀ j, f (Y j)) →
        (F.filter (Many Z w)).card ≤ (changedColumns Z Y).card :=
  rare_rows inc short pos small

theorem one_block (S : Finset I) (a : Grid J I → ℕ)
    (outside : ∀ Z j, a (clear Z j S) = a Z) :
    (∑ Z : Grid J I, if Many Z w S then 0 else a Z) * Fintype.card J ≤
      (∑ Z, a Z) * ((w+1) * 2^S.card) :=
  clear_charge S w a outside

theorem rare (inc : Monotone f) (short : Short f w) (pos : ∃ Z, f Z)
    (small : 2^(w*t) * (positives f).card < 2^Fintype.card I)
    (rows : 2*((w+1)*2^w) ≤ Fintype.card J) :
    4^t * (repairable J f b).card ≤ 2^b * 3^t * Fintype.card (Grid J I) :=
  array_bound inc short pos small rows b

end CheckControls

#print axioms CheckControls.family
#print axioms CheckControls.forced
#print axioms CheckControls.one_block
#print axioms CheckControls.rare
