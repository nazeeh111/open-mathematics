import Upper

namespace Tangrams.RepeatFilter
open Upper

/-- Two disjoint equal windows of size `k` may not occupy a factor of length
at most `cutoff`. -/
def SeparatedRepeats {α : Type} (word : Nat → α) (total k cutoff : Nat) : Prop :=
  ∀ i j, i + k ≤ j → j + k ≤ total → j - i + k ≤ cutoff →
    ¬ EqualWindows word i j k

private theorem disjoint_twin {tiles : List Twin} {length : Nat}
    (cover : (tiles.flatMap Twin.positions).Perm (List.range length))
    {t : Twin} (ht : t ∈ tiles) (order : t.first < t.second) (positive : 0 < t.size) :
    t.first + t.size ≤ t.second := by
  obtain ⟨before, after, decomposition⟩ := List.append_of_mem ht
  have nd := cover.nodup_iff.mpr List.nodup_range
  rw [decomposition, List.flatMap_append, List.flatMap_cons] at nd
  have ndRest := (List.sublist_append_right _ _).nodup nd
  have ndTile := (List.sublist_append_left _ _).nodup ndRest
  by_cases separate : t.first + t.size ≤ t.second
  · exact separate
  exfalso
  have both := (List.pairwise_append.mp ndTile).2.2
  have left : t.second ∈ (List.range t.size).map (t.first + ·) :=
    List.mem_map.mpr ⟨t.second - t.first, List.mem_range.mpr (by omega), by omega⟩
  have right : t.second ∈ (List.range t.size).map (t.second + ·) :=
    List.mem_map.mpr ⟨0, List.mem_range.mpr positive, by simp⟩
  exact both _ left _ right rfl

/-- Any local paired factor exceeding the smaller cutoff supplies a pair
of disjoint equal length-`k` blocks contained in the same factor. -/
theorem reduce_local_cutoff {α β : Type} {code : α → Nat → β} {width k : Nat}
    (widthBound : 10 * (width - 1) ≤ 256)
    (small : ∀ a b : α, a ≠ b → ∀ phase length : Nat, phase < 256 → 0 < length →
      length ≤ 10 * (k-1) → ¬ PairedFactor (ReadWindow code a b phase) 0 length)
    (repeatFree : ∀ a b : α, a ≠ b →
      SeparatedRepeats (fun i => ReadWindow code a b 0 i) 512 k (10 * (width-1))) :
    LocalAvoidanceAt width code := by
  intro a b unequal phase length phaseBound positive lenBound paired
  by_cases short : length ≤ 10 * (k-1)
  · exact small a b unequal phase length phaseBound positive short paired
  · obtain ⟨tiles, count, cover, matching⟩ := paired
    have lengthEq : length = 2 * (tiles.map Twin.size).sum := by
      simpa only [positions_length, List.length_range] using cover.length_eq.symm
    obtain ⟨tile, present, maximal⟩ := longest_twin (tiles := tiles) (by
      intro h
      simp [h] at lengthEq
      omega)
    have bound := Nat.le_trans (sum_size_le tiles tile.size maximal) (Nat.mul_le_mul_right _ count)
    have long : k ≤ tile.size := by omega
    obtain ⟨sizePositive, ordered, inside, same⟩ := matching tile present
    have apart := disjoint_twin cover present ordered sizePositive
    apply repeatFree a b unequal (phase+tile.first) (phase+tile.second) (by omega)
      (by omega) (by omega)
    intro z hz
    have h := same z (by omega)
    simpa only [ReadWindow, Nat.zero_add, Nat.add_assoc] using h

def phaseKey {α : Type} (code : α → Nat → Nat) (a b : α) (phase : Nat) : Nat :=
  (List.range 12).foldl (fun key j => 5 * key + ReadWindow code a b phase j) 0

theorem phaseKey_eq {α : Type} {code : α → Nat → Nat} {a b c d : α} {p q : Nat}
    (equal : ∀ j < 12, ReadWindow code a b p j = ReadWindow code c d q j) :
    phaseKey code a b p = phaseKey code c d q := by
  have mapped : (List.range 12).map (ReadWindow code a b p) =
      (List.range 12).map (ReadWindow code c d q) :=
    List.map_congr_left (fun j hj => equal j (List.mem_range.mp hj))
  simpa only [phaseKey, List.foldl_map, Function.comp_def] using
    congrArg (List.foldl (fun total digit => 5 * total + digit) 0) mapped

/- The bucket records adjacent phases together. The shift by one groups
   phase 21 with phase 22 for the concrete codebook. -/
def PhaseBuckets {α : Type} (code : α → Nat → Nat) (decode : Nat → Nat) : Prop :=
  ∀ a b : α, a ≠ b → ∀ phase < 256,
    decode (phaseKey code a b phase) = (phase + 1) / 2

private theorem read_join {α : Type} {code : α → Nat → Nat} {a b : α} {i j : Nat}
    (bound : i + j < 512) :
    ReadWindow code a b 0 (i + j) =
      if i < 256 then ReadWindow code a b (i % 256) j
      else ReadWindow code b a (i % 256) j := by
  split
  next h =>
    simp [ReadWindow, Nat.mod_eq_of_lt h]
  next h =>
    have hi : i % 256 = i - 256 := by omega
    have hs : i - 256 + j < 256 := by omega
    have hsum : i + j - 256 = i - 256 + j := by omega
    simp [ReadWindow, hi, hs, hsum, show ¬ i + j < 256 by omega]

theorem separation_of_phaseBuckets {α : Type} {code : α → Nat → Nat}
    {decode : Nat → Nat} (buckets : PhaseBuckets code decode) (a b : α) (unequal : a ≠ b) :
    SeparatedRepeats (ReadWindow code a b 0) 512 12 180 := by
  intro i j apart endBound span equal
  let left x := if x < 256 then a else b
  let right x := if x < 256 then b else a
  have diff (x : Nat) : left x ≠ right x := by
    dsimp [left, right]
    split
    · exact unequal
    · exact Ne.symm unequal
  have lookup (x : Nat) := buckets (left x) (right x) (diff x) (x % 256) (by omega)
  have same : phaseKey code (left i) (right i) (i % 256) =
      phaseKey code (left j) (right j) (j % 256) := by
    apply phaseKey_eq
    intro t ht
    have hread (x : Nat) (hx : x + t < 512) :
        ReadWindow code a b 0 (x + t) =
          ReadWindow code (left x) (right x) (x % 256) t := by
      rw [read_join hx]
      dsimp [left, right]
      split <;> simp_all
    exact (hread i (by omega)).symm.trans ((equal t ht).trans (hread j (by omega)))
  have sameBucket := (lookup i).symm.trans ((congrArg decode same).trans (lookup j))
  omega

theorem reduce_source17_cutoff {code : Fin 17 → Nat → Nat} {decode : Nat → Nat}
    (buckets : PhaseBuckets code decode)
    (small : ∀ a b : Fin 17, a ≠ b → ∀ phase length : Nat, phase < 256 → 0 < length →
      length ≤ 110 → ¬ PairedFactor (ReadWindow code a b phase) 0 length) :
    LocalAvoidanceAt 19 code := by
  exact reduce_local_cutoff (width := 19) (k := 12) (by decide) small
    (separation_of_phaseBuckets buckets)

#print axioms reduce_source17_cutoff
end Tangrams.RepeatFilter
