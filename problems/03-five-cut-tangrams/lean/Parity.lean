import Upper

namespace Tangrams.Parity

open Upper

def rangeLetters {α : Type} (word : Nat → α) (start length : Nat) : List α :=
  (List.range' start length).map word

private theorem twin_is_double {α : Type} (word : Nat → α) (start : Nat)
    (tile : Twin)
    (h : EqualWindows word (start + tile.first) (start + tile.second) tile.size) :
    let piece := (List.range tile.size).map (fun j => word (start + (tile.first + j)))
    tile.positions.map (fun j => word (start + j)) = piece ++ piece := by
  dsimp [Twin.positions]
  simp only [List.map_append, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro j hj
  simpa only [Nat.add_assoc] using (h j (List.mem_range.mp hj)).symm

private theorem count_tiles_even {α : Type} [DecidableEq α] (word : Nat → α)
    (start : Nat) (tiles : List Twin) (letter : α)
    (h : ∀ tile ∈ tiles,
      EqualWindows word (start + tile.first) (start + tile.second) tile.size) :
    (List.count letter ((tiles.flatMap Twin.positions).map (fun i => word (start + i)))) % 2 = 0 := by
  induction tiles with
  | nil => simp
  | cons tile tiles ih =>
    have tail := ih (fun tile ht => h tile (List.mem_cons_of_mem _ ht))
    have head := twin_is_double word start tile (h tile (by simp))
    simp only [List.flatMap_cons, List.map_append, List.count_append, head] at ⊢
    omega

/-- A paired factor contains each letter an even number of times. -/
theorem paired_even {α : Type} [DecidableEq α] {word : Nat → α} {start length : Nat}
    (h : PairedFactor word start length) (letter : α) :
    (List.count letter (rangeLetters word start length)) % 2 = 0 := by
  obtain ⟨tiles, _, coverage, twins⟩ := h
  have hc := (coverage.map (fun j => word (start + j))).count_eq letter
  have ht := count_tiles_even word start tiles letter (fun tile hm => (twins tile hm).2.2.2)
  rw [hc] at ht
  simpa [rangeLetters, List.range'_eq_map_range, List.map_map, Function.comp_def] using ht

def prefixMask (word : Nat → Nat) : Nat → BitVec 5
  | 0 => 0
  | n + 1 => prefixMask word n ^^^ BitVec.twoPow 5 (word n)

/-- Packed letter parities for every prefix from length zero to `size`. -/
def prefixMasks (word : Nat → Nat) : Nat → Array (BitVec 5)
  | 0 => #[0]
  | n + 1 =>
    let masks := prefixMasks word n
    masks.push (masks[n]! ^^^ BitVec.twoPow 5 (word n))

theorem prefixMasks_size (word : Nat → Nat) (size : Nat) :
    (prefixMasks word size).size = size + 1 := by
  induction size with
  | zero => rfl
  | succ n ih => simp [prefixMasks, ih]

theorem get_prefixMasks (word : Nat → Nat) {size i : Nat} (hi : i ≤ size) :
    (prefixMasks word size)[i]! = prefixMask word i := by
  induction size generalizing i with
  | zero =>
    have he : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    have oldSize := prefixMasks_size word n
    have newSize := prefixMasks_size word (n + 1)
    by_cases h : i ≤ n
    · rw [getElem!_pos (prefixMasks word (n + 1)) i (by omega)]
      have hOld : i < (prefixMasks word n).size := by omega
      simp only [prefixMasks, Array.getElem_push_lt hOld]
      rw [← getElem!_pos (prefixMasks word n) i hOld]
      exact ih h
    · have he : i = n + 1 := by omega
      subst i
      rw [getElem!_pos (prefixMasks word (n + 1)) (n + 1) (by omega)]
      simp only [prefixMasks, Array.getElem_push, oldSize, Nat.lt_irrefl, dite_false,
        prefixMask, ih (Nat.le_refl n)]

private theorem rangeLetters_append {α : Type} (word : Nat → α) (start n m : Nat) :
    rangeLetters word start (n + m) =
      rangeLetters word start n ++ rangeLetters word (start + n) m := by
  simp only [rangeLetters, ← List.map_append]
  congr 1
  simpa only [Nat.one_mul] using (List.range'_append (s := start) (m := n) (n := m) (step := 1)).symm

private theorem mask_bit (word : Nat → Nat) (n a : Nat) (ha : a < 5) :
    (prefixMask word n).getLsbD a =
      decide ((List.count a (rangeLetters word 0 n)) % 2 = 1) := by
  induction n with
  | zero => simp [prefixMask, rangeLetters]
  | succ n ih =>
    have singleton : rangeLetters word (0 + n) 1 = [word n] := by
      simp [rangeLetters, List.range']
    rw [prefixMask, BitVec.getLsbD_xor, BitVec.getLsbD_twoPow, ih,
      rangeLetters_append, singleton, List.count_append]
    simp only [List.count_cons, List.count_nil, Nat.zero_add]
    by_cases he : word n = a
    · simp only [he, ha, decide_true, Bool.true_and, beq_self_eq_true, if_true]
      by_cases ht : List.count a (rangeLetters word 0 n) % 2 = 1
      · have hv : ¬ (List.count a (rangeLetters word 0 n) + 1) % 2 = 1 := by omega
        simp [ht, hv]
      · have hv : (List.count a (rangeLetters word 0 n) + 1) % 2 = 1 := by omega
        simp [ht, hv]
    · simp [he]

/-- Two indexed reads suffice once the prefix parity table has been built. -/
def evenRange (masks : Array (BitVec 5)) (start length : Nat) : Bool :=
  masks[start]! == masks[start + length]!

theorem evenRange_eq_true {word : Nat → Nat} {start length size : Nat}
    (bound : start + length ≤ size)
    (h : ∀ a, (List.count a (rangeLetters word start length)) % 2 = 0) :
    evenRange (prefixMasks word size) start length = true := by
  unfold evenRange
  rw [get_prefixMasks word (by omega : start ≤ size), get_prefixMasks word bound]
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq
  intro a ha
  rw [mask_bit _ _ _ ha, mask_bit _ _ _ ha, rangeLetters_append, List.count_append]
  simp only [Nat.zero_add]
  have he := h a
  by_cases ht : List.count a (rangeLetters word 0 start) % 2 = 1
  · have hs : (List.count a (rangeLetters word 0 start) +
        List.count a (rangeLetters word start length)) % 2 = 1 := by omega
    simp [ht, hs]
  · have hs : ¬ (List.count a (rangeLetters word 0 start) +
        List.count a (rangeLetters word start length)) % 2 = 1 := by omega
    simp [ht, hs]

theorem reject_of_evenRange_false {word : Nat → Nat} {start length size : Nat}
    (bound : start + length ≤ size)
    (rejected : evenRange (prefixMasks word size) start length = false) :
    ¬ PairedFactor word start length := by
  intro paired
  have result := evenRange_eq_true bound (paired_even paired)
  rw [rejected] at result
  contradiction

theorem reject_readWindow_of_evenRange_false {α : Type} {code : α → Nat → Nat}
    {a b : α} {start length size : Nat} (bound : start + length ≤ size)
    (rejected : evenRange (prefixMasks (ReadWindow code a b 0) size) start length = false) :
    ¬ PairedFactor (ReadWindow code a b start) 0 length := by
  rintro ⟨tiles, budget, coverage, pairs⟩
  apply reject_of_evenRange_false bound rejected
  refine ⟨tiles, budget, coverage, ?_⟩
  intro tile htile
  obtain ⟨positive, order, inside, same⟩ := pairs tile htile
  refine ⟨positive, order, inside, ?_⟩
  intro j hj
  simpa only [ReadWindow, Nat.zero_add, Nat.add_assoc] using same j hj

#print axioms reject_of_evenRange_false

end Tangrams.Parity
