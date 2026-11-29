import Lean

namespace Tangrams.Upper

def EqualWindows {α : Type} (w : Nat → α) (first second size : Nat) : Prop :=
  ∀ j < size, w (first + j) = w (second + j)

def BlockWord {α β : Type} (code : α → Nat → β) (source : Nat → α) :
    Nat → β :=
  fun i => code (source (i / 256)) (i % 256)

def ReadWindow {α β : Type} (code : α → Nat → β) (a b : α)
    (phase j : Nat) : β :=
  if phase + j < 256 then code a (phase + j) else code b (phase + j - 256)

def Decode {α : Type} (next : Nat → Bool) (phase : Nat) (a b : α) : α :=
  if next phase then b else a

/- A local condition on pairs of distinct source letters. The choice of
   which letter to read depends only on the phase. -/
def AnchoredAt {α β : Type} (width : Nat) (code : α → Nat → β)
    (next : Nat → Bool) : Prop :=
  ∀ a b c d : α, a ≠ b → c ≠ d →
    ∀ phase phase' : Nat, phase < 256 → phase' < 256 →
      (∀ j < width, ReadWindow code a b phase j = ReadWindow code c d phase' j) →
      phase = phase' ∧ Decode next phase a b = Decode next phase' c d

abbrev Anchored {α β : Type} (code : α → Nat → β) (next : Nat → Bool) : Prop :=
  AnchoredAt 19 code next

private theorem read_block_word {α β : Type} (code : α → Nat → β)
    (source : Nat → α) {i j : Nat} (hj : j < 256) :
    BlockWord code source (i + j) =
      ReadWindow code (source (i / 256)) (source (i / 256 + 1)) (i % 256) j := by
  unfold BlockWord ReadWindow
  split
  next h =>
    have hdiv : (i + j) / 256 = i / 256 := by omega
    have hmod : (i + j) % 256 = i % 256 + j := by omega
    rw [hdiv, hmod]
  next h =>
    have hdiv : (i + j) / 256 = i / 256 + 1 := by omega
    have hmod : (i + j) % 256 = i % 256 + j - 256 := by omega
    rw [hdiv, hmod]

private theorem decode_windows {α β : Type} {code : α → Nat → β}
    {next : Nat → Bool} {width : Nat} (widthBound : width ≤ 22)
    (anchor : AnchoredAt width code next) {source : Nat → α}
    (neighbors : ∀ i, source i ≠ source (i + 1)) {i j : Nat}
    (equal : EqualWindows (BlockWord code source) i j width) :
    i % 256 = j % 256 ∧
      Decode next (i % 256) (source (i / 256)) (source (i / 256 + 1)) =
      Decode next (j % 256) (source (j / 256)) (source (j / 256 + 1)) := by
  apply anchor _ _ _ _ (neighbors _) (neighbors _) _ _
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  intro t ht
  have ht256 : t < 256 := by omega
  simpa only [read_block_word code source ht256] using equal t ht

def SourceDistance {α : Type} (source : Nat → α) : Prop :=
  ∀ i j size, i < j → EqualWindows source i j size → 10 * size ≤ j - i

/-- Decoding one symbol per 256 positions turns an image repetition with a
common sampled window into a source repetition. -/
theorem image_distance_at {α β : Type} {code : α → Nat → β}
    {next : Nat → Bool} {width : Nat} (widthBound : width ≤ 22)
    (anchor : AnchoredAt width code next) {source : Nat → α}
    (distance : SourceDistance source) {i j size : Nat}
    (positions : i < j) (long : width ≤ size)
    (equal : EqualWindows (BlockWord code source) i j size) :
    9 * size < j - i := by
  have neighbors : ∀ k, source k ≠ source (k + 1) := by
    intro k h
    have hwindow : EqualWindows source k (k + 1) 1 := by
      intro t ht
      have ht0 : t = 0 := by omega
      simpa [ht0] using h
    have := distance k (k + 1) 1 (by omega) hwindow
    omega
  have phase : i % 256 = j % 256 :=
    (decode_windows widthBound anchor neighbors (fun t ht => equal t (by omega))).1
  let step : Nat := if next (i % 256) then 1 else 0
  let samples : Nat := (size - width) / 256 + 1
  have lifted : EqualWindows source (i / 256 + step) (j / 256 + step) samples := by
    intro t ht
    have eq_window : EqualWindows (BlockWord code source) (i + 256 * t) (j + 256 * t) width := by
      intro x hx
      have hbound : 256 * t + x < size := by dsimp [samples] at ht; omega
      simpa only [Nat.add_assoc] using equal (256 * t + x) hbound
    have recovered := (decode_windows widthBound anchor neighbors eq_window).2
    simp only [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide : 0 < 256),
      ← phase] at recovered
    unfold Decode at recovered
    dsimp [step]
    split
    · rename_i hs
      simp only [hs, if_true] at recovered
      simpa only [Nat.add_assoc, Nat.add_comm t 1] using recovered
    · rename_i hs
      simp only [hs, if_false, Nat.add_zero] at recovered ⊢
      exact recovered
  have src_positions : i / 256 + step < j / 256 + step := by omega
  have gap := distance _ _ samples src_positions lifted
  dsimp [samples] at gap
  omega

theorem image_distance {α β : Type} {code : α → Nat → β}
    {next : Nat → Bool} (anchor : Anchored code next) {source : Nat → α}
    (distance : SourceDistance source) {i j size : Nat}
    (positions : i < j) (long : 19 ≤ size)
    (equal : EqualWindows (BlockWord code source) i j size) :
    9 * size < j - i :=
  image_distance_at (by decide : 19 ≤ 22) anchor distance positions long equal

/-- In a factor of length twice its half-length with at most five pairs,
a longest paired block has length at least one fifth of the half-length.
Its start-to-start displacement is at most the total length minus its own. -/
theorem longest_repeat_cutoff_at {half longest gap width : Nat}
    (maximum : half ≤ 5 * longest)
    (inside : gap + longest ≤ 2 * half)
    (distance : width ≤ longest → 9 * longest < gap) :
    2 * half ≤ 10 * (width - 1) := by
  by_cases hl : width ≤ longest
  · have := distance hl
    omega
  · omega

theorem longest_repeat_cutoff {half longest gap : Nat}
    (maximum : half ≤ 5 * longest)
    (inside : gap + longest ≤ 2 * half)
    (distance : 19 ≤ longest → 9 * longest < gap) :
    2 * half ≤ 180 :=
  longest_repeat_cutoff_at maximum inside distance

#print axioms image_distance
#print axioms longest_repeat_cutoff


structure Twin where
  first : Nat
  second : Nat
  size : Nat

def Twin.positions (tile : Twin) : List Nat :=
  (List.range tile.size).map (tile.first + ·) ++
  (List.range tile.size).map (tile.second + ·)

def PairedFactor {α : Type} (word : Nat → α) (start length : Nat) : Prop :=
  ∃ tiles : List Twin, tiles.length ≤ 5 ∧
    List.Perm (tiles.flatMap Twin.positions) (List.range length) ∧
    ∀ tile ∈ tiles, 0 < tile.size ∧ tile.first < tile.second ∧
      tile.second + tile.size ≤ length ∧
      EqualWindows word (start + tile.first) (start + tile.second) tile.size

theorem positions_length (tiles : List Twin) :
    (tiles.flatMap Twin.positions).length = 2 * (tiles.map Twin.size).sum := by
  induction tiles with
  | nil => simp
  | cons tile rest ih =>
    simp [Twin.positions, ih, Nat.mul_add, Nat.two_mul, Nat.add_assoc]

theorem longest_twin {tiles : List Twin} (nonempty : tiles ≠ []) :
    ∃ tile ∈ tiles, ∀ other ∈ tiles, other.size ≤ tile.size := by
  induction tiles with
  | nil => contradiction
  | cons tile rest ih =>
    by_cases empty : rest = []
    · simp [empty]
    · obtain ⟨best, hb, hm⟩ := ih empty
      by_cases h : tile.size ≤ best.size
      · refine ⟨best, by simp [hb], ?_⟩
        intro other ho
        rcases List.mem_cons.mp ho with rfl | ho
        · exact h
        · exact hm other ho
      · refine ⟨tile, by simp, ?_⟩
        intro other ho
        rcases List.mem_cons.mp ho with rfl | ho
        · exact Nat.le_refl _
        · exact Nat.le_trans (hm other ho) (by omega)

theorem sum_size_le (tiles : List Twin) (bound : Nat)
    (h : ∀ t ∈ tiles, t.size ≤ bound) :
    (tiles.map Twin.size).sum ≤ tiles.length * bound := by
  induction tiles with
  | nil => simp
  | cons tile rest ih =>
    have hhead := h tile (List.mem_cons_self)
    have htail := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
    omega

/- The local check examines every factor of bounded length in each ordered
   pair of distinct blocks. Its offsets are relative to the factor start. -/
def LocalAvoidanceAt {α β : Type} (width : Nat) (code : α → Nat → β) : Prop :=
  ∀ a b : α, a ≠ b → ∀ phase length : Nat, phase < 256 →
    0 < length → length ≤ 10 * (width - 1) →
      ¬ PairedFactor (ReadWindow code a b phase) 0 length

abbrev LocalAvoidance {α β : Type} (code : α → Nat → β) : Prop :=
  LocalAvoidanceAt 19 code

theorem block_word_avoids_paired_at {α β : Type} {code : α → Nat → β}
    {next : Nat → Bool} {width : Nat} (widthBound : width ≤ 22)
    (anchor : AnchoredAt width code next)
    (localAvoidance : LocalAvoidanceAt width code) {source : Nat → α}
    (distance : SourceDistance source) (start length : Nat) (positive : 0 < length) :
    ¬ PairedFactor (BlockWord code source) start length := by
  rintro ⟨tiles, count, coverage, double⟩
  have size_eq : length = 2 * (tiles.map Twin.size).sum := by
    simpa only [positions_length, List.length_range] using coverage.length_eq.symm
  obtain ⟨tile, ht, longest⟩ := longest_twin (tiles := tiles) (by
    intro h
    simp [h] at size_eq
    omega)
  have sum_bound := sum_size_le tiles tile.size longest
  have max_bound : (tiles.map Twin.size).sum ≤ 5 * tile.size :=
    Nat.le_trans sum_bound (Nat.mul_le_mul_right _ count)
  obtain ⟨_, order, inside, matched⟩ := double tile ht
  have short : length ≤ 10 * (width - 1) := by
    rw [size_eq]
    apply longest_repeat_cutoff_at (longest := tile.size)
      (gap := tile.second - tile.first) max_bound (by omega)
    intro h
    have far := image_distance_at widthBound anchor distance (by omega) h matched
    omega
  have neighbors : source (start / 256) ≠ source (start / 256 + 1) := by
    intro h
    have hwindow : EqualWindows source (start / 256) (start / 256 + 1) 1 := by
      intro t ht
      have ht0 : t = 0 := by omega
      simpa [ht0] using h
    have := distance _ _ 1 (by omega) hwindow
    omega
  apply localAvoidance _ _ neighbors (start % 256) length (Nat.mod_lt _ (by decide)) positive short
  refine ⟨tiles, count, coverage, ?_⟩
  intro t htile
  obtain ⟨hsize, horder, hend, hs⟩ := double t htile
  refine ⟨hsize, horder, hend, ?_⟩
  intro j hj
  have hfirst : t.first + j < 256 := by omega
  have hsecond : t.second + j < 256 := by omega
  simp only [Nat.zero_add]
  rw [← read_block_word code source (i := start) hfirst,
    ← read_block_word code source (i := start) hsecond]
  simpa only [Nat.add_assoc] using hs j hj

theorem block_word_avoids_paired {α β : Type} {code : α → Nat → β}
    {next : Nat → Bool} (anchor : Anchored code next)
    (localAvoidance : LocalAvoidance code) {source : Nat → α}
    (distance : SourceDistance source) (start length : Nat) (positive : 0 < length) :
    ¬ PairedFactor (BlockWord code source) start length :=
  block_word_avoids_paired_at (by decide : 19 ≤ 22) anchor localAvoidance
    distance start length positive

#print axioms block_word_avoids_paired_at
#print axioms block_word_avoids_paired
end Tangrams.Upper
