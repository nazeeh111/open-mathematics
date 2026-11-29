import Greedy

namespace Tangrams.MateBounds

open Upper Greedy

/-- The letter-mask table may include extra bits. Every genuine occurrence
must be included. -/
def LetterMasksSound {width : Nat} (word : Nat → Nat)
    (masks : Nat → BitVec width) : Prop :=
  ∀ q, q < width → (masks (word q)).getLsbD q = true

/-- Every match to the window at `p` appears in its mask. -/
def OccurrenceMasksSound {width : Nat} (word : Nat → Nat)
    (occ : Nat → Nat → BitVec width) : Prop :=
  ∀ p q k, q < width → q + k ≤ width → EqualWindows word p q k →
    (occ p k).getLsbD q = true

/-- Intersect the mask for each letter, shifted to align its offset to the
window start. The recurrence also lets callers reuse entries for shorter
windows at the same starting position. -/
def occMask {width : Nat} (word : Nat → Nat) (masks : Nat → BitVec width)
    (p : Nat) : Nat → BitVec width
  | 0 => BitVec.allOnes width
  | k + 1 => occMask word masks p k &&& (masks (word (p + k)) >>> k)

theorem occMask_sound {width : Nat} {word : Nat → Nat} {masks : Nat → BitVec width}
    (sound : LetterMasksSound word masks) :
    OccurrenceMasksSound word (occMask word masks) := by
  intro p q k hq hfit equal
  induction k with
  | zero => simp [occMask, BitVec.getLsbD_allOnes, hq]
  | succ k ih =>
    have head := ih (by omega) (fun j hj => equal j (by omega))
    have tail := sound (q + k) (by omega)
    rw [← equal k (by omega)] at tail
    simp [occMask, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, head,
      Nat.add_comm k q, tail]

/-- Lookup for a set bit in the closed interval `[lo, hi]`. The saturated
subtraction leaves an empty selection when the interval is empty. -/
def rangeAny {width : Nat} (mask : BitVec width) (lo hi : Nat) : Bool :=
  let restricted := (mask.toNat / 2 ^ lo) % 2 ^ (hi + 1 - lo)
  restricted != 0

theorem rangeAny_sound {width lo hi q : Nat} {mask : BitVec width}
    (hlo : lo ≤ q) (hhi : q ≤ hi) (_hq : q < width)
    (present : mask.getLsbD q = true) :
    rangeAny mask lo hi = true := by
  have hsum : q - lo + lo = q := by omega
  have hrange : q - lo < hi + 1 - lo := by omega
  have hbit : ((mask.toNat / 2 ^ lo) % 2 ^ (hi + 1 - lo)).testBit (q - lo) = true := by
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hsum, hrange,
      decide_true, Bool.true_and]
    exact present
  unfold rangeAny
  apply bne_iff_ne.mpr
  intro hz
  simp [hz] at hbit

/-- Candidate mate starts are clipped to the factor and to the disjoint
region on either side of the current substring. -/
def matePossible {width : Nat} (mask : BitVec width) (start length pos span : Nat) : Bool :=
  (decide (span ≤ pos) && rangeAny mask start (start + (pos - span))) ||
    rangeAny mask (start + pos + span) (start + (length - span))

theorem matePossible_sound {width : Nat} {word : Nat → Nat}
    {occ : Nat → Nat → BitVec width} (complete : OccurrenceMasksSound word occ)
    {start length pos span : Nat} (fit : start + length ≤ width)
    (mate : HasMate word start length pos span) :
    matePossible (occ (start + pos) span) start length pos span = true := by
  obtain ⟨positive, posFit, q, mateFit, order, equal⟩ := mate
  have qWidth : start + q < width := by omega
  have occurs := complete (start + pos) (start + q) span qWidth (by omega) equal
  unfold matePossible
  rcases order with left | right
  · have hit := rangeAny_sound (lo := start + pos + span) (hi := start + (length - span))
      (q := start + q) (by omega) (by omega) qWidth occurs
    simp [hit]
  · have leftFit : span ≤ pos := by omega
    have hit := rangeAny_sound (lo := start) (hi := start + (pos - span))
      (q := start + q) (by omega) (by omega) qWidth occurs
    simp [hit, leftFit]

def longestBy (possible : Nat → Bool) : Nat → Nat → Nat
  | 0, reached => reached
  | fuel + 1, reached =>
    if possible (reached + 1) then longestBy possible fuel (reached + 1) else reached

theorem longestBy_upper {possible : Nat → Bool} {fuel reached span : Nat}
    (limit : span ≤ reached + fuel)
    (accept : ∀ k, reached < k → k ≤ span → possible k = true) :
    span ≤ longestBy possible fuel reached := by
  induction fuel generalizing reached with
  | zero => simpa [longestBy] using limit
  | succ fuel ih =>
    by_cases done : span ≤ reached
    · by_cases step : possible (reached + 1) = true
      · simp only [longestBy, step, if_true]
        apply ih (by omega)
        intro k hk hs
        exact accept k (by omega) hs
      · simp [longestBy, step, done]
    · have step := accept (reached + 1) (by omega) (by omega)
      simp only [longestBy, step, if_true]
      apply ih (by omega)
      intro k hk hs
      exact accept k (by omega) hs

/-- Try successively longer windows up to the supplied cap. -/
def mateBound {width : Nat} (occ : Nat → Nat → BitVec width)
    (cap start length pos : Nat) : Nat :=
  longestBy (fun span => matePossible (occ (start + pos) span) start length pos span)
    (min cap (length - pos)) 0

theorem hasMate_shorten {α : Type} {word : Nat → α} {start length pos span k : Nat}
    (positive : 0 < k) (small : k ≤ span) (mate : HasMate word start length pos span) :
    HasMate word start length pos k := by
  obtain ⟨_, posFit, q, mateFit, order, equal⟩ := mate
  refine ⟨positive, by omega, q, by omega, ?_, ?_⟩
  · rcases order with left | right
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · intro j hj
    exact equal j (by omega)

theorem mateBound_tops {width : Nat} {word : Nat → Nat}
    {occ : Nat → Nat → BitVec width} (complete : OccurrenceMasksSound word occ)
    {cap start length pos span : Nat} (fit : start + length ≤ width)
    (capped : span ≤ cap) (mate : HasMate word start length pos span) :
    span ≤ mateBound occ cap start length pos := by
  have posFit := mate.2.1
  unfold mateBound
  apply longestBy_upper (by omega)
  intro k positive small
  exact matePossible_sound complete fit (hasMate_shorten positive small mate)

#print axioms mateBound_tops

end Tangrams.MateBounds
