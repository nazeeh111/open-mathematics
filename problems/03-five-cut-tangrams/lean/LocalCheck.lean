import Upper
namespace Tangrams.Upper

def erasePositions (remaining positions : List Nat) : List Nat :=
  positions.foldl List.erase remaining

theorem erasePositions_perm {u v : List Nat} (h : u.Perm v) (p : List Nat) :
    (erasePositions u p).Perm (erasePositions v p) := by
  induction p generalizing u v with
  | nil => exact h
  | cons x xs ih => exact ih (h.erase x)

theorem erasePositions_append (p rest : List Nat) :
    erasePositions (p ++ rest) p = rest := by
  induction p with
  | nil => rfl
  | cons x xs ih => simpa [erasePositions] using ih

/- A rejection checker. Returning false certifies impossibility; true is
   deliberately allowed to overapproximate. Candidate production can omit
   tiles only after a separate completeness proof. -/
def coverSearch (candidates : List Twin) : Nat → List Nat → Bool
  | 0, remaining => remaining.isEmpty
  | fuel + 1, remaining => remaining.isEmpty || candidates.any (fun tile =>
      tile.positions.all remaining.contains &&
      coverSearch candidates fuel (erasePositions remaining tile.positions))

theorem coverSearch_complete (candidates tiles : List Twin) (fuel : Nat)
    (budget : tiles.length ≤ fuel)
    (available : ∀ tile ∈ tiles, tile ∈ candidates)
    {remaining : List Nat}
    (cover : remaining.Perm (tiles.flatMap Twin.positions)) :
    coverSearch candidates fuel remaining = true := by
  induction fuel generalizing tiles remaining with
  | zero =>
    have ht : tiles = [] := List.length_eq_zero_iff.mp (by omega)
    subst tiles
    have hr : remaining = [] := List.length_eq_zero_iff.mp (by simpa using cover.length_eq)
    subst remaining
    rfl
  | succ fuel ih =>
    cases tiles with
    | nil =>
      have hr : remaining = [] := List.length_eq_zero_iff.mp (by simpa using cover.length_eq)
      subst remaining
      simp [coverSearch]
    | cons tile rest =>
      have hc : (erasePositions remaining tile.positions).Perm
          (rest.flatMap Twin.positions) := by
        have h := erasePositions_perm cover tile.positions
        simpa [erasePositions_append] using h
      have hr := ih rest (by simpa using budget)
        (by intro t ht; exact available t (by simp [ht])) hc
      simp only [coverSearch, Bool.or_eq_true, List.any_eq_true]
      refine Or.inr ⟨tile, available tile (by simp), ?_⟩
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_, hr⟩
      apply List.all_eq_true.mpr
      intro position hp
      apply List.contains_iff_mem.mpr
      apply cover.symm.subset
      simp only [List.flatMap_cons, List.mem_append]
      exact Or.inl hp
end Tangrams.Upper

namespace Tangrams.Upper

def equalWindowsBool {α : Type} [DecidableEq α] (word : Nat → α)
    (start : Nat) (tile : Twin) : Bool :=
  (List.range tile.size).all (fun j => decide
    (word (start + tile.first + j) = word (start + tile.second + j)))

def candidateTiles {α : Type} [DecidableEq α] (word : Nat → α)
    (start length : Nat) : List Twin :=
  (List.range length).flatMap fun first =>
  (List.range length).flatMap fun second =>
  (List.range (length + 1)).filterMap fun size =>
    let tile : Twin := ⟨first, second, size⟩
    if 0 < size && first < second && second + size ≤ length &&
        equalWindowsBool word start tile then some tile else none

theorem candidateTiles_complete {α : Type} [DecidableEq α]
    (word : Nat → α) (start length : Nat) (tile : Twin)
    (positive : 0 < tile.size) (ordered : tile.first < tile.second)
    (inside : tile.second + tile.size ≤ length)
    (equal : EqualWindows word (start + tile.first) (start + tile.second) tile.size) :
    tile ∈ candidateTiles word start length := by
  have he : equalWindowsBool word start tile = true := by
    simp only [equalWindowsBool, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    exact equal
  simp only [candidateTiles, List.mem_flatMap, List.mem_range]
  refine ⟨tile.first, by omega, tile.second, by omega, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨tile.size, List.mem_range.mpr (by omega), ?_⟩
  cases tile
  simp_all

def pairedSearch {α : Type} [DecidableEq α] (word : Nat → α)
    (start length : Nat) : Bool :=
  coverSearch (candidateTiles word start length) 5 (List.range length)

theorem pairedSearch_complete {α : Type} [DecidableEq α]
    {word : Nat → α} {start length : Nat}
    (paired : PairedFactor word start length) :
    pairedSearch word start length = true := by
  obtain ⟨tiles, budget, cover, valid⟩ := paired
  apply coverSearch_complete _ tiles 5 budget ?_ cover.symm
  intro tile ht
  obtain ⟨positive, ordered, inside, equal⟩ := valid tile ht
  exact candidateTiles_complete word start length tile positive ordered inside equal

theorem pairedSearch_reject {α : Type} [DecidableEq α]
    {word : Nat → α} {start length : Nat}
    (rejected : pairedSearch word start length = false) :
    ¬ PairedFactor word start length := by
  intro paired
  have := pairedSearch_complete paired
  simp_all

#print axioms pairedSearch_reject
end Tangrams.Upper

namespace Tangrams.Upper

/-- A capacity guard cheaply eliminates factors too long for the remaining
number of pairs. `cap` bounds the number of covered positions per twin. -/
def capacitySearch (candidates : List Twin) (cap : Nat) : Nat → List Nat → Bool
  | 0, remaining => remaining.isEmpty
  | fuel + 1, remaining =>
    decide (remaining.length ≤ (fuel + 1) * cap) &&
      (remaining.isEmpty || candidates.any (fun tile =>
        tile.positions.all remaining.contains &&
        capacitySearch candidates cap fuel (erasePositions remaining tile.positions)))

private theorem cover_capacity (tiles : List Twin) (cap : Nat)
    (bound : ∀ tile ∈ tiles, tile.positions.length ≤ cap) :
    (tiles.flatMap Twin.positions).length ≤ tiles.length * cap := by
  induction tiles with
  | nil => simp
  | cons tile rest ih =>
    have ht := bound tile (by simp)
    have hr := ih (by intro t h; exact bound t (by simp [h]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul]
    omega

theorem capacitySearch_complete (candidates tiles : List Twin) (fuel cap : Nat)
    (budget : tiles.length ≤ fuel)
    (available : ∀ tile ∈ tiles, tile ∈ candidates)
    (capacity : ∀ tile ∈ tiles, tile.positions.length ≤ cap)
    {remaining : List Nat}
    (cover : remaining.Perm (tiles.flatMap Twin.positions)) :
    capacitySearch candidates cap fuel remaining = true := by
  induction fuel generalizing tiles remaining with
  | zero =>
    have ht : tiles = [] := List.length_eq_zero_iff.mp (by omega)
    subst tiles
    have hr : remaining = [] := List.length_eq_zero_iff.mp (by simpa using cover.length_eq)
    subst remaining
    rfl
  | succ fuel ih =>
    have hc : remaining.length ≤ (fuel + 1) * cap := by
      rw [cover.length_eq]
      exact Nat.le_trans (cover_capacity tiles cap capacity) (Nat.mul_le_mul_right cap budget)
    simp only [capacitySearch, hc, decide_true, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
    cases tiles with
    | nil =>
      have hr : remaining = [] := List.length_eq_zero_iff.mp (by simpa using cover.length_eq)
      subst remaining
      exact Or.inl rfl
    | cons tile rest =>
      have hr := ih rest (by simpa using budget)
        (by intro t ht; exact available t (by simp [ht]))
        (by intro t ht; exact capacity t (by simp [ht]))
        (by simpa [erasePositions_append] using erasePositions_perm cover tile.positions)
      refine Or.inr ⟨tile, available tile (by simp), ?_⟩
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_, hr⟩
      apply List.all_eq_true.mpr
      intro position hp
      apply List.contains_iff_mem.mpr
      apply cover.symm.subset
      simp only [List.flatMap_cons, List.mem_append]
      exact Or.inl hp

#print axioms capacitySearch_complete
end Tangrams.Upper

namespace Tangrams.Upper
deriving instance DecidableEq for Twin

def leftSearch (candidates : List Twin) (cap : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, head :: tail =>
    decide ((head :: tail).length ≤ (fuel + 1) * cap) &&
      candidates.any (fun tile => tile.positions.contains head &&
        tile.positions.all (head :: tail).contains &&
        leftSearch candidates cap fuel (erasePositions (head :: tail) tile.positions))

theorem leftSearch_complete (candidates tiles : List Twin) (fuel cap : Nat)
    (budget : tiles.length ≤ fuel)
    (available : ∀ tile ∈ tiles, tile ∈ candidates)
    (capacity : ∀ tile ∈ tiles, tile.positions.length ≤ cap)
    {remaining : List Nat}
    (cover : remaining.Perm (tiles.flatMap Twin.positions)) :
    leftSearch candidates cap fuel remaining = true := by
  induction fuel generalizing tiles remaining with
  | zero =>
    have ht : tiles = [] := List.length_eq_zero_iff.mp (by omega)
    subst tiles
    have hr : remaining = [] := List.length_eq_zero_iff.mp (by simpa using cover.length_eq)
    subst remaining
    rfl
  | succ fuel ih =>
    cases remaining with
    | nil => rfl
    | cons head tail =>
      have hm : head ∈ tiles.flatMap Twin.positions := cover.subset (by simp)
      obtain ⟨tile, ht, hp⟩ := List.mem_flatMap.mp hm
      have perm := List.perm_cons_erase ht
      have shuffled := cover.trans (perm.flatMap_right Twin.positions)
      have restcover : (erasePositions (head :: tail) tile.positions).Perm
          ((tiles.erase tile).flatMap Twin.positions) := by
        simpa [erasePositions_append] using erasePositions_perm shuffled tile.positions
      have hr := ih (tiles.erase tile)
        (by have hh := List.length_erase_of_mem ht; omega)
        (by intro t h; exact available t (List.mem_of_mem_erase h))
        (by intro t h; exact capacity t (List.mem_of_mem_erase h)) restcover
      have hc : (head :: tail).length ≤ (fuel + 1) * cap := by
        rw [cover.length_eq]
        exact Nat.le_trans (cover_capacity tiles cap capacity) (Nat.mul_le_mul_right cap budget)
      simp only [leftSearch, hc, decide_true, Bool.true_and, List.any_eq_true]
      refine ⟨tile, available tile ht, ?_⟩
      have hf : tile.positions.all (head :: tail).contains = true := by
        apply List.all_eq_true.mpr
        intro x hx
        apply List.contains_iff_mem.mpr
        apply shuffled.symm.subset
        simp only [List.flatMap_cons, List.mem_append]
        exact Or.inl hx
      simp [hp, hf, hr]

#print axioms leftSearch_complete
end Tangrams.Upper

namespace Tangrams.Upper

theorem leftSearch_reject {α : Type} [DecidableEq α]
    {word : Nat → α} {start length cap : Nat}
    (bounded : (candidateTiles word start length).all
      (fun tile => decide (tile.positions.length ≤ cap)) = true)
    (rejected : leftSearch (candidateTiles word start length) cap 5
      (List.range length) = false) : ¬ PairedFactor word start length := by
  intro paired
  obtain ⟨tiles, budget, cover, valid⟩ := paired
  have available : ∀ tile ∈ tiles, tile ∈ candidateTiles word start length := by
    intro tile ht
    obtain ⟨hp, ho, hi, he⟩ := valid tile ht
    exact candidateTiles_complete word start length tile hp ho hi he
  have capacity : ∀ tile ∈ tiles, tile.positions.length ≤ cap := by
    intro tile ht
    have h := List.all_eq_true.mp bounded tile (available tile ht)
    exact of_decide_eq_true h
  have yes := leftSearch_complete _ tiles 5 cap budget available capacity cover.symm
  simp_all
end Tangrams.Upper

namespace Tangrams.Upper

def commonLength {α : Type} [DecidableEq α] (word : Nat → α)
    (first second : Nat) : Nat → Nat
  | 0 => 0
  | limit + 1 => if word first = word second then
      1 + commonLength word (first + 1) (second + 1) limit else 0

theorem commonLength_complete {α : Type} [DecidableEq α] (word : Nat → α)
    (first second limit size : Nat) (bound : size ≤ limit)
    (equal : EqualWindows word first second size) :
    size ≤ commonLength word first second limit := by
  induction limit generalizing first second size with
  | zero => simpa [commonLength] using bound
  | succ limit ih =>
    cases size with
    | zero => omega
    | succ size =>
      have he : word first = word second := by simpa using equal 0 (by omega)
      have tail : EqualWindows word (first + 1) (second + 1) size := by
        intro j hj
        have := equal (j + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      have ht := ih (first + 1) (second + 1) size (by omega) tail
      simp [commonLength, he]
      omega

def fastCandidates {α : Type} [DecidableEq α] (word : Nat → α)
    (start length : Nat) : List Twin :=
  (List.range length).flatMap fun first =>
  (List.range length).flatMap fun second =>
    if first < second then
      (List.range (commonLength word (start + first) (start + second) (length - second))).map
        (fun k => ⟨first, second, k + 1⟩)
    else []

theorem fastCandidates_complete {α : Type} [DecidableEq α]
    (word : Nat → α) (start length : Nat) (tile : Twin)
    (positive : 0 < tile.size) (ordered : tile.first < tile.second)
    (inside : tile.second + tile.size ≤ length)
    (equal : EqualWindows word (start + tile.first) (start + tile.second) tile.size) :
    tile ∈ fastCandidates word start length := by
  have hbound : tile.size ≤ commonLength word (start + tile.first)
      (start + tile.second) (length - tile.second) :=
    commonLength_complete _ _ _ _ _ (by omega) equal
  simp only [fastCandidates, List.mem_flatMap, List.mem_range]
  refine ⟨tile.first, by omega, tile.second, by omega, ?_⟩
  rw [if_pos ordered]
  apply List.mem_map.mpr
  refine ⟨tile.size - 1, List.mem_range.mpr (by omega), ?_⟩
  have hs : tile.size - 1 + 1 = tile.size := by omega
  cases tile
  simpa using hs

theorem fastSearch_reject {α : Type} [DecidableEq α]
    {word : Nat → α} {start length cap : Nat}
    (bounded : (fastCandidates word start length).all
      (fun tile => decide (tile.positions.length ≤ cap)) = true)
    (rejected : leftSearch (fastCandidates word start length) cap 5
      (List.range length) = false) : ¬ PairedFactor word start length := by
  intro paired
  obtain ⟨tiles, budget, cover, valid⟩ := paired
  have available : ∀ tile ∈ tiles, tile ∈ fastCandidates word start length := by
    intro tile ht
    obtain ⟨hp, ho, hi, he⟩ := valid tile ht
    exact fastCandidates_complete word start length tile hp ho hi he
  have capacity : ∀ tile ∈ tiles, tile.positions.length ≤ cap := by
    intro tile ht
    exact of_decide_eq_true (List.all_eq_true.mp bounded tile (available tile ht))
  have yes := leftSearch_complete _ tiles 5 cap budget available capacity cover.symm
  simp_all
end Tangrams.Upper

namespace Tangrams.Upper

theorem pairedFactor_transfer {α β : Type} {word : Nat → α} {other : Nat → β}
    {start offset length : Nat} (map : α → β)
    (same : ∀ j < length, other (offset + j) = map (word (start + j)))
    (paired : PairedFactor word start length) :
    PairedFactor other offset length := by
  obtain ⟨tiles, hb, hp, hv⟩ := paired
  refine ⟨tiles, hb, hp, ?_⟩
  intro tile ht
  obtain ⟨positive, ordered, inside, equal⟩ := hv tile ht
  refine ⟨positive, ordered, inside, ?_⟩
  intro j hj
  have hf : tile.first + j < length := by omega
  have hs : tile.second + j < length := by omega
  rw [Nat.add_assoc, Nat.add_assoc, same _ hf, same _ hs]
  have he := equal j hj
  simpa only [Nat.add_assoc] using congrArg map he

end Tangrams.Upper
