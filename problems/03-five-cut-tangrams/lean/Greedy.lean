import Upper

namespace Tangrams.Greedy

open Upper

/-- A local substring has a same-length disjoint copy within the factor. -/
def HasMate {α : Type} (word : Nat → α) (start length position span : Nat) : Prop :=
  0 < span ∧ position + span ≤ length ∧
    ∃ mate, mate + span ≤ length ∧
      (position + span ≤ mate ∨ mate + span ≤ position) ∧
      EqualWindows word (start + position) (start + mate) span

private def run (bound : Nat → Nat) (length : Nat) : Nat → Nat → Bool
  | 0, cursor => decide (length ≤ cursor)
  | steps + 1, cursor =>
    if length ≤ cursor then true else run bound length steps (cursor + bound cursor)

/-- Starting at zero, advance by the supplied repeat length up to ten times.
For rejection, the supplied values may overestimate the true lengths. -/
def greedyCover (bound : Nat → Nat) (length : Nat) : Bool := run bound length 10 0

private theorem run_of_endpoints {bound : Nat → Nat} {length steps cursor : Nat}
    (ends : List Nat) (budget : ends.length ≤ steps)
    (progress : ∀ p, cursor ≤ p → p < length →
      ∃ e ∈ ends, p < e ∧ e ≤ p + bound p) :
    run bound length steps cursor = true := by
  induction steps generalizing cursor ends with
  | zero =>
    have empty : ends = [] := List.length_eq_zero_iff.mp (by omega)
    have done : length ≤ cursor := by
      refine Classical.byContradiction (fun h => ?_)
      obtain ⟨e, he, _⟩ := progress cursor (by omega) (by omega)
      simp [empty] at he
    simp [run, done]
  | succ steps ih =>
    by_cases done : length ≤ cursor
    · simp [run, done]
    simp only [run, if_neg done]
    obtain ⟨e, he, hegt, hele⟩ := progress cursor (by omega) (by omega)
    apply ih (ends.erase e)
    · have hl := List.length_erase_of_mem he
      omega
    · intro p hp hl
      obtain ⟨f, hf, hfgt, hfle⟩ := progress p (by omega) hl
      exact ⟨f, (List.mem_erase_of_ne (by omega)).mpr hf, hfgt, hfle⟩

def endpoints (tiles : List Twin) : List Nat :=
  tiles.flatMap (fun t => [t.first + t.size, t.second + t.size])

theorem endpoints_length (tiles : List Twin) :
    (endpoints tiles).length = 2 * tiles.length := by
  induction tiles with
  | nil => rfl
  | cons tile tiles ih =>
    simp only [endpoints, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil]
    change 2 + (endpoints tiles).length = 2 * (tiles.length + 1)
    omega

private theorem mem_twin_left (tile : Twin) {p : Nat} (h : p < tile.size) :
    tile.first + p ∈ (List.range tile.size).map (tile.first + ·) :=
  List.mem_map.mpr ⟨p, List.mem_range.mpr h, rfl⟩

private theorem mem_twin_right (tile : Twin) {p : Nat} (h : p < tile.size) :
    tile.second + p ∈ (List.range tile.size).map (tile.second + ·) :=
  List.mem_map.mpr ⟨p, List.mem_range.mpr h, rfl⟩

private theorem twin_disjoint (tile : Twin) (pos : 0 < tile.size)
    (order : tile.first < tile.second) (nodup : tile.positions.Nodup) :
    tile.first + tile.size ≤ tile.second := by
  refine Classical.byContradiction (fun h => ?_)
  have offset : tile.second - tile.first < tile.size := by omega
  have left := mem_twin_left tile offset
  have hit : tile.first + (tile.second - tile.first) = tile.second := by omega
  rw [hit] at left
  have right := mem_twin_right tile (p := 0) pos
  simp only [Nat.add_zero] at right
  unfold Twin.positions at nodup
  exact (List.pairwise_append.mp nodup).2.2 _ left _ right rfl

theorem endpoints_cover {α : Type} {word : Nat → α} {start length : Nat}
    {bound : Nat → Nat} (tops : ∀ pos span, HasMate word start length pos span → span ≤ bound pos)
    {tiles : List Twin}
    (coverage : List.Perm (tiles.flatMap Twin.positions) (List.range length))
    (valid : ∀ tile ∈ tiles, 0 < tile.size ∧ tile.first < tile.second ∧
      tile.second + tile.size ≤ length ∧
      EqualWindows word (start + tile.first) (start + tile.second) tile.size)
    {p : Nat} (hp : p < length) :
    ∃ e ∈ endpoints tiles, p < e ∧ e ≤ p + bound p := by
  have hm := coverage.mem_iff.mpr (List.mem_range.mpr hp)
  obtain ⟨tile, htile, pos⟩ := List.mem_flatMap.mp hm
  obtain ⟨positive, order, inside, same⟩ := valid tile htile
  have nd := coverage.nodup_iff.mpr List.nodup_range
  have disjoint := twin_disjoint tile positive order ((List.pairwise_flatMap.mp nd).1 tile htile)
  unfold Twin.positions at pos
  rcases List.mem_append.mp pos with left | right
  · obtain ⟨offset, inrange, rfl⟩ := List.mem_map.mp left
    have off : offset < tile.size := List.mem_range.mp inrange
    have mate : HasMate word start length (tile.first + offset) (tile.size - offset) := by
      refine ⟨by omega, by omega, tile.second + offset, by omega, Or.inl (by omega), ?_⟩
      intro j hj
      simpa only [Nat.add_assoc] using same (offset + j) (by omega)
    have advance := tops _ _ mate
    refine ⟨tile.first + tile.size, ?_, by omega, by omega⟩
    exact List.mem_flatMap.mpr ⟨tile, htile, by simp⟩
  · obtain ⟨offset, inrange, rfl⟩ := List.mem_map.mp right
    have off : offset < tile.size := List.mem_range.mp inrange
    have mate : HasMate word start length (tile.second + offset) (tile.size - offset) := by
      refine ⟨by omega, by omega, tile.first + offset, by omega, Or.inr (by omega), ?_⟩
      intro j hj
      simpa only [Nat.add_assoc] using (same (offset + j) (by omega)).symm
    have advance := tops _ _ mate
    refine ⟨tile.second + tile.size, ?_, by omega, by omega⟩
    exact List.mem_flatMap.mpr ⟨tile, htile, by simp⟩

/-- Each advance completes at least one previously unfinished piece of any
paired tiling. A paired factor has at most ten pieces. -/
theorem paired_greedy {α : Type} {word : Nat → α} {start length : Nat}
    {bound : Nat → Nat} (tops : ∀ pos span, HasMate word start length pos span → span ≤ bound pos)
    (paired : PairedFactor word start length) : greedyCover bound length = true := by
  obtain ⟨tiles, budget, coverage, valid⟩ := paired
  apply run_of_endpoints (endpoints tiles) (by rw [endpoints_length]; omega)
  intro p _ hp
  exact endpoints_cover tops coverage valid hp

theorem reject_of_greedy_false {α : Type} {word : Nat → α} {start length : Nat}
    {bound : Nat → Nat} (tops : ∀ pos span, HasMate word start length pos span → span ≤ bound pos)
    (rejected : greedyCover bound length = false) : ¬ PairedFactor word start length := by
  intro paired
  have accepted := paired_greedy tops paired
  rw [rejected] at accepted
  contradiction

#print axioms reject_of_greedy_false

end Tangrams.Greedy
