import MapFolding
import RemotePin

/-!
Exact MV assignments for the word A 0 ... 0 C, and infeasibility
in the static layer-order model at every width 2m+5.
-/

namespace MapFolding.PhysicalRemotePin

inductive Pin where
  | ordinary | a | c
  deriving BEq, DecidableEq

def width (m : Nat) := 2*m+5

/-- Even columns carry the word A 0^(m+1) C. -/
def pinAt (m i : Nat) : Pin :=
  if i = 0 then .a else if i = m+2 then .c else .ordinary

def seamForward (m row col : Nat) : Bool :=
  let pin := if col % 2 == 0 then pinAt m (col/2) else .ordinary
  let flipped := (pin == Pin.a && row == 0) || (pin == Pin.c && row == 1)
  ((row+col) % 2 == 0) != flipped

def alongForward (m row col : Nat) : Bool :=
  let pin := pinAt m ((col+1)/2)
  let flipped := (pin == Pin.a && row != 0) || (pin == Pin.c && row != 2)
  (col % 2 == 0) != flipped

private def mountain (row col : Nat) (forward : Bool) : Bool :=
  if (row+col) % 2 == 0 then forward else !forward

/-- The generator uses true for mountain as required by Assignment. Its
rank directions are those of the Python generator before MV conversion. -/
def assignment (m : Nat) : Assignment (width m) where
  horizontalMountain := fun e => mountain e.1.val e.2.val (seamForward m e.1.val e.2.val)
  verticalMountain := fun e => mountain e.1.val e.2.val (alongForward m e.1.val e.2.val)

private theorem valley_bit (row col : Nat) (forward : Bool) :
    (!mountain row col forward) = ((!forward) != ((row+col)%2 == 1)) := by
  by_cases even : (row+col)%2 = 0
  · have notOdd : (row+col)%2 ≠ 1 := by omega
    cases forward <;> simp [mountain, even, notOdd]
  · have odd : (row+col)%2 = 1 := by omega
    cases forward <;> simp [mountain, even, odd]

/-- Python serializes a valley as one, using the XOR of the reversed
direction with the checkerboard parity at the first cell. -/
theorem seam_serialized_bit (m : Nat) (e : HCrease (width m)) :
    (!(assignment m).horizontalMountain e) =
      ((!seamForward m e.1.val e.2.val) != ((e.1.val+e.2.val)%2 == 1)) :=
  valley_bit e.1.val e.2.val (seamForward m e.1.val e.2.val)

theorem along_serialized_bit (m : Nat) (e : VCrease (width m)) :
    (!(assignment m).verticalMountain e) =
      ((!alongForward m e.1.val e.2.val) != ((e.1.val+e.2.val)%2 == 1)) :=
  valley_bit e.1.val e.2.val (alongForward m e.1.val e.2.val)

private def directed (a b : Cell n) (side : Side) (forward : Bool) : Crease n :=
  if forward then ⟨a,b,side⟩ else ⟨b,a,side⟩

private def decoded (a b : Cell n) (side : Side) (isMountain : Bool) : Crease n :=
  if (a.1.val+a.2.val) % 2 == 0 then
    if isMountain then ⟨a,b,side⟩ else ⟨b,a,side⟩
  else
    if isMountain then ⟨b,a,side⟩ else ⟨a,b,side⟩

private theorem decoded_mountain (a b : Cell n) (side : Side) (forward : Bool) :
    decoded a b side (mountain a.1.val a.2.val forward) = directed a b side forward := by
  cases parity : ((a.1.val+a.2.val) % 2 == 0) <;> cases forward <;>
    simp [decoded, mountain, directed, parity]

private def column (m j : Nat) : Fin (width m) :=
  ⟨j % width m, Nat.mod_lt _ (by unfold width; omega)⟩

private def cell (m : Nat) (row : Fin 3) (j : Nat) : Cell (width m) :=
  (row,column m j)

private theorem seam_at (m : Nat) (row : Fin 2) {j : Nat} (inside : j < width m) :
    (assignment m).segment (.inl (row,⟨j,inside⟩)) =
      directed (cell m row.castSucc j) (cell m row.succ j)
        (if row.val % 2 == 0 then .bottom else .top) (seamForward m row.val j) := by
  have exactColumn : column m j = ⟨j, inside⟩ := Fin.ext (Nat.mod_eq_of_lt inside)
  simp only [cell, exactColumn]
  exact decoded_mountain (row.castSucc,⟨j,inside⟩) (row.succ,⟨j,inside⟩) _ _

private theorem along_at (m : Nat) (row : Fin 3) {j : Nat} (inside : j+1 < width m) :
    (assignment m).segment (.inr (row,⟨j,by omega⟩)) =
      directed (cell m row j) (cell m row (j+1))
        (if j % 2 == 0 then .right else .left) (alongForward m row.val j) := by
  have atJ : column m j = ⟨j,by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have next : column m (j+1) = ⟨j+1,inside⟩ := Fin.ext (Nat.mod_eq_of_lt inside)
  simp only [cell, atJ, next]
  exact decoded_mountain (row,⟨j,by omega⟩) (row,⟨j+1,inside⟩) _ _

private abbrev Rank (m : Nat) := Cell (width m) → Fin (3*width m)

private def read (rank : Rank m) (row : Fin 3) (j : Nat) : Nat :=
  (rank (cell m row j)).val

private def Respects (m : Nat) (rank : Rank m) : Prop :=
  ∀ e, rank ((assignment m).segment e).lower < rank ((assignment m).segment e).upper

private theorem seam_rank (m : Nat) (rank : Rank m) (respects : Respects m rank)
    (row : Fin 2) {j : Nat} (inside : j < width m) :
    if seamForward m row.val j then read rank row.castSucc j < read rank row.succ j
    else read rank row.succ j < read rank row.castSucc j := by
  have order := respects (.inl (row,⟨j,inside⟩))
  rw [seam_at m row inside] at order
  cases direction : seamForward m row.val j <;> simpa [direction, directed, read, Fin.lt_def] using order

private theorem along_rank (m : Nat) (rank : Rank m) (respects : Respects m rank)
    (row : Fin 3) {j : Nat} (inside : j+1 < width m) :
    if alongForward m row.val j then read rank row j < read rank row (j+1)
    else read rank row (j+1) < read rank row j := by
  have order := respects (.inr (row,⟨j,by omega⟩))
  rw [along_at m row inside] at order
  cases direction : alongForward m row.val j <;> simpa [direction, directed, read, Fin.lt_def] using order

private def RankTotal (rank : Rank m) : Prop :=
  ∀ x y, x ≠ y → rank x < rank y ∨ rank y < rank x

private def view (rank : Rank m) (total : RankTotal rank) : RemotePin.Ranks where
  a := read rank 2
  b := read rank 1
  c := read rank 0
  outerDistinct := fun j => by
    have different : cell m 2 j ≠ cell m 0 j := by
      intro same
      have eq := congrArg Prod.fst same
      exact (by decide : (2 : Fin 3) ≠ 0) eq
    have compares := total _ _ different
    change read rank 2 j < read rank 0 j ∨ read rank 0 j < read rank 2 j at compares
    omega

private theorem even_seams (m : Nat) (rank : Rank m) (respects : Respects m rank)
    {j : Nat} (inside : j+1 < width m) (notFirst : 0 < j) (even : j%2 = 0) :
    read rank 0 j < read rank 1 j ∧ read rank 2 j < read rank 1 j := by
  have ordinary : pinAt m (j/2) = Pin.ordinary := by
    simp [pinAt, show j/2 ≠ 0 by omega, show j/2 ≠ m+2 by unfold width at inside; omega]
  have upper := seam_rank m rank respects 0 (show j < width m by omega)
  have lower := seam_rank m rank respects 1 (show j < width m by omega)
  exact ⟨by simpa [seamForward, even, ordinary, Nat.add_mod] using upper,
    by simpa [seamForward, even, ordinary, Nat.add_mod] using lower⟩

private theorem odd_seams (m : Nat) (rank : Rank m) (respects : Respects m rank)
    {j : Nat} (inside : j < width m) (odd : j%2 = 1) :
    read rank 1 j < read rank 0 j ∧ read rank 1 j < read rank 2 j := by
  have upper := seam_rank m rank respects 0 inside
  have lower := seam_rank m rank respects 1 inside
  exact ⟨by simpa [seamForward, odd, Nat.add_mod] using upper,
    by simpa [seamForward, odd, Nat.add_mod] using lower⟩

private def Separate (m : Nat) (rank : Rank m) : Prop :=
  ∀ (e f : Segment (width m)), ((assignment m).segment e).side = ((assignment m).segment f).side →
    ¬ MapFolding.Alternates (fun a b => rank a < rank b) ((assignment m).segment e) ((assignment m).segment f)

private theorem regular_at (m : Nat) (rank : Rank m) (total : RankTotal rank)
    (respects : Respects m rank) (separate : Separate m rank)
    {j : Nat} (notFirst : 0 < j) (inside : j+2 < width m) :
    RemotePin.RegularAt (view rank total) j := by
  have jBound : j+1 < width m := by omega
  have ordinary : pinAt m ((j+1)/2) = Pin.ordinary := by
    simp [pinAt, show (j+1)/2 ≠ 0 by omega,
      show (j+1)/2 ≠ m+2 by unfold width at inside; omega]
  have sameForward (row : Nat) : alongForward m row j = (j % 2 == 0) := by
    simp [alongForward, ordinary, show (Pin.ordinary == Pin.a) = false by decide,
      show (Pin.ordinary == Pin.c) = false by decide]
  have middle := along_rank m rank respects 1 jBound
  have noCross := separate (.inr (2,⟨j,by omega⟩)) (.inr (0,⟨j,by omega⟩))
  rw [along_at m 2 jBound, along_at m 0 jBound] at noCross
  by_cases even : j%2 = 0
  · have oddNext : (j+1)%2 = 1 := by omega
    have e := even_seams m rank respects jBound notFirst even
    have o := odd_seams m rank respects jBound oddNext
    simp only [RemotePin.RegularAt, even, if_true]
    simp only [RemotePin.Regular, view]
    refine ⟨e.2,e.1,?_,o.2,o.1,?_⟩
    · simpa [sameForward, even] using middle
    · simpa [sameForward, even, directed, MapFolding.Alternates, RemotePin.Alternates,
        Fin.lt_def, read] using noCross
  · have odd : j%2 = 1 := by omega
    have evenNext : (j+1)%2 = 0 := by omega
    have e := even_seams m rank respects inside (show 0 < j+1 by omega) evenNext
    have o := odd_seams m rank respects (show j < width m by omega) odd
    simp only [RemotePin.RegularAt, even, if_false]
    simp only [RemotePin.Regular, view]
    refine ⟨e.2,e.1,?_,o.2,o.1,?_⟩
    · simpa [sameForward, even] using middle
    · simpa [sameForward, even, directed, MapFolding.Alternates, RemotePin.Alternates,
        Fin.lt_def, read] using noCross

private theorem left_pin (m : Nat) (rank : Rank m) (total : RankTotal rank)
    (respects : Respects m rank) : RemotePin.LeftPin (view rank total) := by
  have zero : 0 < width m := by unfold width; omega
  have one : 1 < width m := by unfold width; omega
  have odd := odd_seams m rank respects one (by decide)
  have up := seam_rank m rank respects 0 zero
  have low := seam_rank m rank respects 1 zero
  have top := along_rank m rank respects 0 one
  have bottom := along_rank m rank respects 2 one
  change read rank 1 0 < read rank 0 0 at up
  change read rank 2 0 < read rank 1 0 at low
  change read rank 0 0 < read rank 0 1 at top
  change read rank 2 1 < read rank 2 0 at bottom
  exact ⟨odd.2,bottom,low,up,top⟩

private theorem right_pin (m : Nat) (rank : Rank m) (total : RankTotal rank)
    (respects : Respects m rank) : RemotePin.RightPin (view rank total) (2*m+3) := by
  let j := 2*m+3
  have jBound : j+1 < width m := by unfold j width; omega
  have odd : j%2 = 1 := by unfold j; omega
  have even : (j+1)%2 = 0 := by omega
  have lastIndex : (j+1)/2 = m+2 := by unfold j; omega
  have isC : pinAt m ((j+1)/2) = Pin.c := by
    simp [pinAt, lastIndex, show m+2 ≠ 0 by omega]
  have prev := odd_seams m rank respects (show j < width m by omega) odd
  have up := seam_rank m rank respects 0 jBound
  have low := seam_rank m rank respects 1 jBound
  have top := along_rank m rank respects 0 jBound
  have bottom := along_rank m rank respects 2 jBound
  have upForward : seamForward m 0 (j+1) = true := by
    simp [seamForward, even, isC, Nat.add_mod]
    decide
  have lowForward : seamForward m 1 (j+1) = true := by
    simp [seamForward, even, isC, Nat.add_mod]
    decide
  have topForward : alongForward m 0 j = true := by
    simp [alongForward, odd, isC]
    decide
  have bottomForward : alongForward m 2 j = false := by
    simp [alongForward, odd, isC]
    decide
  have ALastBelow : read rank 0 (j+1) < read rank 1 (j+1) := by
    simpa [upForward] using up
  have CLastAbove : read rank 1 (j+1) < read rank 2 (j+1) := by
    simpa [lowForward] using low
  have AIncreases : read rank 0 j < read rank 0 (j+1) := by
    simpa [topForward] using top
  have CDecreases : read rank 2 (j+1) < read rank 2 j := by
    simpa [bottomForward] using bottom
  exact ⟨prev.1,AIncreases,ALastBelow,CLastAbove,CDecreases⟩

/-- The complete assignment for opposite terminal pins has no valid
stack at any width 2m+5 in MapFolding's static layer-order model. -/
theorem no_valid_stack (m : Nat) : ¬ ∃ below, ValidStack (assignment m) below := by
  intro existsStack
  obtain ⟨rank, checked⟩ := (exists_rank_iff_validStack (assignment m)).mpr existsStack
  obtain ⟨_, _, total, respects, separate⟩ := (check_iff (assignment m) rank).mp checked
  have index : 2*(m+1)+1 = 2*m+3 := by omega
  apply RemotePin.remote_pins_contradict (view rank total) (m+1) (left_pin m rank total respects)
  · rw [index]
    exact right_pin m rank total respects
  · intro offset within
    exact regular_at m rank total respects separate (by omega) (by unfold width; omega)

theorem no_rank_certificate (m : Nat) : ¬ ∃ rank, check (assignment m) rank = true :=
  fun checked => no_valid_stack m ((exists_rank_iff_validStack (assignment m)).mp checked)

end MapFolding.PhysicalRemotePin
