import IndexedLabels

open DecisionTreeLearning.IndexedLabels

private def blocks (_ : Bool) : List Bool := [false, true]
private def designated (_ : Bool) : Bool := true
private def selected (label : Bool) : Bool := label
private def bits (point label offset : Bool) : Bool := label && offset && point

-- The same group toggle changes the true block only for its selected label.
example (point : Bool) :
    (indexedParity blocks (toggleGroup designated selected (bits point)) true ^^
      indexedParity blocks (bits point) true) = true :=
  indexedToggle blocks designated selected (bits point) true (by decide) (by decide)

example (point : Bool) :
    (indexedParity blocks (toggleGroup designated selected (bits point)) false ^^
      indexedParity blocks (bits point) false) = false :=
  indexedToggle blocks designated selected (bits point) false (by decide) (by decide)

private def sample : List Bool := [false, true]

private theorem preserves : List.Perm (sample.map Bool.not) sample :=
  List.Perm.swap false true []

private theorem pointToggle (point : Bool) :
    bits (Bool.not point) = toggleGroup designated selected (bits point) := by
  funext label offset
  cases point <;> cases label <;> cases offset <;> rfl

-- Every constant prediction fails on exactly one of the two completions.
example (prediction : Bool) :
    2 * sample.countP (fun point => indexedParity blocks (bits point) true != prediction) = 2 :=
  halfErrorsOfMissingBit sample Bool.not bits blocks designated selected true prediction
    (by decide) (by decide) rfl preserves (fun point _ => pointToggle point)

#print axioms DecisionTreeLearning.IndexedLabels.indexedToggle
#print axioms DecisionTreeLearning.IndexedLabels.halfErrorsOfPairing
#print axioms DecisionTreeLearning.IndexedLabels.halfErrorsOfMissingBit
