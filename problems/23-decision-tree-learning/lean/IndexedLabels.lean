import Lean

namespace DecisionTreeLearning.IndexedLabels

variable {Label Offset Point : Type}

def parity (coordinates : List Offset) (bits : Offset → Bool) : Bool :=
  match coordinates with
  | [] => false
  | c :: cs => bits c ^^ parity cs bits

private theorem parityCongr (coordinates : List Offset) (f g : Offset → Bool)
    (agree : ∀ c ∈ coordinates, f c = g c) :
    parity coordinates f = parity coordinates g := by
  induction coordinates with
  | nil => rfl
  | cons c cs ih =>
    simp only [parity]
    rw [agree c (by simp), ih (fun d hd => agree d (by simp [hd]))]

private theorem paritySingleToggle [DecidableEq Offset] (coordinates : List Offset)
    (bits : Offset → Bool) (designated : Offset) (flip : Bool)
    (unique : coordinates.Nodup) (present : designated ∈ coordinates) :
    parity coordinates (fun c => if c = designated then bits c ^^ flip else bits c) =
      (parity coordinates bits ^^ flip) := by
  induction coordinates with
  | nil => simp at present
  | cons c cs ih =>
    obtain ⟨notInTail, distinctTail⟩ := List.nodup_cons.mp unique
    by_cases head : c = designated
    · subst c
      have unchanged := parityCongr cs
        (fun d => if d = designated then bits d ^^ flip else bits d) bits (by
          intro d hd
          have other : d ≠ designated := fun eq => notInTail (eq ▸ hd)
          simp [other])
      simpa [parity, unchanged] using
        (Bool.xor_right_comm (bits designated) flip (parity cs bits))
    · have inTail : designated ∈ cs := by
        simpa [Ne.symm head] using present
      simp only [parity, if_neg head, ih distinctTail inTail]
      rw [Bool.xor_assoc]

/-- The pair of a label and an offset identifies a coordinate, so different
labels have disjoint blocks. Each block may use a different offset list. -/
def indexedParity (blocks : Label → List Offset) (bits : Label → Offset → Bool)
    (trueLabel : Label) : Bool :=
  parity (blocks trueLabel) (bits trueLabel)

/-- Toggle one designated coordinate for each label in the chosen group. -/
def toggleGroup [DecidableEq Offset] (designated : Label → Offset)
    (selected : Label → Bool) (bits : Label → Offset → Bool)
    (label : Label) (offset : Offset) : Bool :=
  if offset = designated label then bits label offset ^^ selected label else bits label offset

/-- The observed parity difference equals the group-membership bit of
the true label. Assumptions concern only the block actually read. -/
theorem indexedToggle [DecidableEq Offset] (blocks : Label → List Offset)
    (designated : Label → Offset) (selected : Label → Bool)
    (bits : Label → Offset → Bool) (trueLabel : Label)
    (unique : (blocks trueLabel).Nodup)
    (present : designated trueLabel ∈ blocks trueLabel) :
    (indexedParity blocks (toggleGroup designated selected bits) trueLabel ^^
      indexedParity blocks bits trueLabel) = selected trueLabel := by
  have applied : indexedParity blocks (toggleGroup designated selected bits) trueLabel =
      (indexedParity blocks bits trueLabel ^^ selected trueLabel) :=
    paritySingleToggle (blocks trueLabel) (bits trueLabel) (designated trueLabel)
      (selected trueLabel) unique present
  rw [applied]
  calc
    _ = ((indexedParity blocks bits trueLabel ^^ indexedParity blocks bits trueLabel) ^^
        selected trueLabel) := Bool.xor_right_comm _ _ _
    _ = _ := by simp

/-- A measure-preserving pairing that negates the target forces exactly half
of the completions to disagree with any constant prediction. -/
theorem halfErrorsOfPairing (sample : List Point) (move : Point → Point)
    (target : Point → Bool) (prediction : Bool)
    (preserves : List.Perm (sample.map move) sample)
    (negates : ∀ x ∈ sample, target (move x) = Bool.not (target x)) :
    2 * sample.countP (fun x => target x != prediction) = sample.length := by
  let error : Point → Bool := fun x => target x != prediction
  have count := preserves.countP_eq error
  rw [List.countP_map] at count
  have complement : sample.countP (error ∘ move) =
      sample.countP (fun x => decide (¬ error x)) := by
    apply List.countP_congr
    intro x hx
    dsimp [error, Function.comp_def]
    rw [negates x hx]
    cases target x <;> cases prediction <;> decide
  rw [complement] at count
  have partition := List.length_eq_countP_add_countP error (l := sample)
  change 2 * sample.countP error = sample.length
  omega

/-- If a completion sample can be paired by toggling an unqueried bit in the
true block, while staying in the same leaf and keeping the true label, a
constant leaf prediction incurs exactly half conditional error. -/
theorem halfErrorsOfMissingBit [DecidableEq Offset] (sample : List Point)
    (move : Point → Point) (bits : Point → Label → Offset → Bool)
    (blocks : Label → List Offset) (designated : Label → Offset)
    (selected : Label → Bool) (trueLabel : Label) (prediction : Bool)
    (unique : (blocks trueLabel).Nodup)
    (present : designated trueLabel ∈ blocks trueLabel)
    (inGroup : selected trueLabel = true)
    (preserves : List.Perm (sample.map move) sample)
    (pointToggle : ∀ x ∈ sample, bits (move x) = toggleGroup designated selected (bits x)) :
    2 * sample.countP (fun x => indexedParity blocks (bits x) trueLabel != prediction) =
      sample.length := by
  apply halfErrorsOfPairing sample move _ prediction preserves
  intro x hx
  rw [pointToggle x hx]
  have difference := indexedToggle blocks designated selected (bits x) trueLabel unique present
  rw [inGroup] at difference
  cases h₁ : indexedParity blocks (toggleGroup designated selected (bits x)) trueLabel <;>
    cases h₂ : indexedParity blocks (bits x) trueLabel <;>
    simp [h₁, h₂] at difference ⊢

end DecisionTreeLearning.IndexedLabels
