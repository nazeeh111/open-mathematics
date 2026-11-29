import MateBounds

namespace Tangrams.MaskIndex
open Upper MateBounds Greedy

set_option exponentiation.threshold 1024

/-- Three bits per letter in increasing position order. -/
def digit (raw i : Nat) : Nat := (raw >>> (3*i)) % 8

def packedKey (raw i k : Nat) : Nat := (raw >>> (3*i)) % 2^(3*k)

theorem packedKey_eq {raw i j k : Nat}
    (h : EqualWindows (digit raw) i j k) :
    packedKey raw i k = packedKey raw j k := by
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases inWidth : x < 3*k
  · have lt : x / 3 < k := by omega
    have bit := congrArg (fun d : Nat => d.testBit (x % 3)) (h (x/3) lt)
    have test (p : Nat) :
        (digit raw (p + x / 3)).testBit (x % 3) = raw.testBit (3*p + x) := by
      change (((raw >>> (3*(p+x/3))) % 2^3).testBit (x%3)) = _
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      simp only [show x % 3 < 3 by omega, decide_true, Bool.true_and]
      congr 1
      omega
    change (digit raw (i+x/3)).testBit (x%3) = (digit raw (j+x/3)).testBit (x%3) at bit
    rw [test i, test j] at bit
    simpa only [packedKey, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, inWidth,
      decide_true, Bool.true_and] using bit
  · simp [packedKey, Nat.testBit_mod_two_pow, inWidth]

def joined (first second : Nat) : Nat := first ||| (second <<< 768)

def RowsFit {α : Type} (rows : α → Nat) : Prop := ∀ a, rows a < 2^768

theorem key_on_first {first second i k : Nat}
    (h : i+k ≤ 256) :
    packedKey (joined first second) i k = packedKey first i k := by
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < 3*k
  · have below : 3*i+x < 768 := by omega
    simp [packedKey, joined, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft, Nat.testBit_or, hx, show ¬768 ≤ 3*i+x by omega]
  · simp [packedKey, Nat.testBit_mod_two_pow, hx]

theorem key_on_second {first second i k : Nat}
    (h : first < 2^768) :
    packedKey (joined first second) (256+i) k = packedKey second i k := by
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < 3*k
  · have high : 768 ≤ 3*(256+i)+x := by omega
    have off : 3*(256+i)+x - 768 = 3*i+x := by omega
    have absent : first.testBit (3*(256+i)+x) = false := by
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) high)
    simp [packedKey, joined, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft, Nat.testBit_or, hx, high, off, absent]
  · simp [packedKey, Nat.testBit_mod_two_pow, hx]

/-- The dictionary may contain extra bits. Every actual interior occurrence
must appear in its row at the corresponding key. -/
def IndexSound {α : Type} (rows : α → Nat) (index : α → Nat → Nat → Nat) : Prop :=
  ∀ a k q, 0 < k → k ≤ 11 → q+k ≤ 256 →
    (index a k (packedKey (rows a) q k)).testBit q = true

def checkRow {α : Type} (rows : α → Nat) (index : α → Nat → Nat → Nat) (a : α) : Bool :=
  (List.range' 1 11).all fun k => (List.range (257-k)).all fun q =>
    (index a k (packedKey (rows a) q k)).testBit q

theorem checkRow_sound {α : Type} {rows : α → Nat} {index : α → Nat → Nat → Nat}
    (check : ∀ a, checkRow rows index a = true) : IndexSound rows index := by
  intro a k q hk hcap hfit
  exact List.all_eq_true.mp
    (List.all_eq_true.mp (check a) k (List.mem_range'.mpr ⟨k-1, by omega, by omega⟩))
    q (List.mem_range.mpr (by omega))

/-- Enumerate only the possible starts of a seam-crossing occurrence. -/
def seamMask (raw k key : Nat) : Nat :=
  (List.range' (257-k) (k-1)).foldl (fun mask q =>
    if packedKey raw q k = key then mask ||| (1 <<< q) else mask) 0

private theorem seamMask_sound {raw k q : Nat} (left : q < 256) (right : 256 < q+k) :
    (seamMask raw k (packedKey raw q k)).testBit q = true := by
  let step := fun mask r => if packedKey raw r k = packedKey raw q k then mask ||| (1 <<< r) else mask
  have preserves (xs : List Nat) (mask : Nat) (hmask : mask.testBit q = true) :
      (xs.foldl step mask).testBit q = true := by
    induction xs generalizing mask with
    | nil => exact hmask
    | cons x xs ih =>
      apply ih
      dsimp [step]
      split
      · simp [Nat.testBit_or, hmask]
      · exact hmask
  have contains : q ∈ List.range' (257-k) (k-1) := by
    apply List.mem_range'.mpr
    refine ⟨q-(257-k), ?_, by omega⟩
    omega
  obtain ⟨before, after, splitAt⟩ := List.append_of_mem contains
  unfold seamMask
  rw [splitAt, List.foldl_append, List.foldl_cons]
  apply preserves
  simp [step, Nat.testBit_or, Nat.testBit_shiftLeft]

def queryRaw {α : Type} (rows : α → Nat) (index : α → Nat → Nat → Nat)
    (a b : α) (p k : Nat) : Nat :=
  let raw := joined (rows a) (rows b)
  let key := packedKey raw p k
  index a k key ||| (index b k key <<< 256) ||| seamMask raw k key

def query {α : Type} (rows : α → Nat) (index : α → Nat → Nat → Nat)
    (a b : α) (p k : Nat) : BitVec 512 :=
  BitVec.ofNat 512 (queryRaw rows index a b p k)

theorem query_sound {α : Type} {rows : α → Nat} {index : α → Nat → Nat → Nat}
    (fit : RowsFit rows) (complete : IndexSound rows index)
    (a b : α) (p q k : Nat) (hq : q < 512) (available : q+k ≤ 512)
    (positive : 0 < k) (small : k ≤ 11)
    (equal : EqualWindows (digit (joined (rows a) (rows b))) p q k) :
    (query rows index a b p k).getLsbD q = true := by
  unfold query queryRaw
  simp only [BitVec.getLsbD_ofNat, hq, decide_true, Bool.true_and, Nat.testBit_or]
  rw [packedKey_eq equal]
  by_cases before : q+k ≤ 256
  · have same := key_on_first (first := rows a) (second := rows b) before
    have bit := complete a k q positive small before
    simp [same, bit]
  by_cases after : 256 ≤ q
  · have represent : q = 256 + (q-256) := by omega
    have same :
        packedKey (joined (rows a) (rows b)) q k = packedKey (rows b) (q-256) k := by
      calc
        packedKey (joined (rows a) (rows b)) q k =
          packedKey (joined (rows a) (rows b)) (256+(q-256)) k :=
            congrArg (fun pos => packedKey (joined (rows a) (rows b)) pos k) represent
        _ = _ := key_on_second (fit a)
    have bit := complete b k (q-256) positive small (by omega)
    simp [Nat.testBit_shiftLeft, after, same, bit]
  have bit := seamMask_sound (raw := joined (rows a) (rows b)) (by omega : q < 256)
    (by omega : 256 < q+k)
  simp [bit]

/-- Treat uncached lengths conservatively so the generic occurrence-mask
interface remains available. The mate checker only uses sizes 1 through 11. -/
def allQueries {α : Type} (rows : α → Nat) (index : α → Nat → Nat → Nat)
    (a b : α) (p k : Nat) : BitVec 512 :=
  if 0 < k ∧ k ≤ 11 then query rows index a b p k else BitVec.allOnes 512

theorem allQueries_sound {α : Type} {rows : α → Nat} {index : α → Nat → Nat → Nat}
    (fit : RowsFit rows) (sound : IndexSound rows index) (a b : α) :
    OccurrenceMasksSound (digit (joined (rows a) (rows b))) (allQueries rows index a b) := by
  intro p q k hq hfit equal
  by_cases h : 0 < k ∧ k ≤ 11
  · simpa [allQueries, h, h.1, h.2] using query_sound fit sound a b p q k hq hfit h.1 h.2 equal
  · simp only [allQueries, if_neg h, BitVec.getLsbD_allOnes, hq, decide_true]

#print axioms allQueries_sound
end Tangrams.MaskIndex

namespace Tangrams.MaskIndex

/-- Open addressing data with 512 packed slots. An empty slot has zero key;
each filled key is stored plus one. A singleton stores its offset plus one.
Larger sets of offsets store a pointer into `multiple`. -/
structure HashRow where
  slots : Nat := 0
  multiple : Nat := 0
  probes : Nat := 0

def hashStart (key : Nat) : Nat :=
  (key * 11400714819323198485 % 2^64) >>> 55

def hashLookup (row : HashRow) (key : Nat) (slot : Nat) : Nat → Nat
  | 0 => 0
  | fuel+1 =>
    let cell := (row.slots >>> (43*slot)) % 2^43
    let stored := cell % 2^34
    if stored = 0 then 0 else
      if stored = key + 1 then
        let value := cell >>> 34
        if value ≤ 256 then 1 <<< (value-1)
        else (row.multiple >>> (256*(value-257))) % 2^256
      else hashLookup row key ((slot+1)%512) fuel

def HashRow.lookup (row : HashRow) (key : Nat) : Nat :=
  hashLookup row key (hashStart key) row.probes

end Tangrams.MaskIndex

namespace Tangrams.MaskIndex
open Upper MateBounds Greedy

def DigitsSound {α : Type} (rows : α → Nat) (code : α → Nat → Nat) : Prop :=
  ∀ a i, i < 256 → digit (rows a) i = code a i

def checkDigits {α : Type} (rows : α → Nat) (code : α → Nat → Nat) (a : α) : Bool :=
  (List.range 256).all fun i => digit (rows a) i == code a i

theorem checkDigits_sound {α : Type} {rows : α → Nat} {code : α → Nat → Nat}
    (verified : ∀ a, checkDigits rows code a = true) : DigitsSound rows code := by
  intro a i hi
  exact beq_iff_eq.mp (List.all_eq_true.mp (verified a) i (List.mem_range.mpr hi))

theorem digit_join {α : Type} {rows : α → Nat} {code : α → Nat → Nat}
    (fit : RowsFit rows) (valid : DigitsSound rows code) (a b : α)
    {i : Nat} (bound : i < 512) :
    digit (joined (rows a) (rows b)) i = ReadWindow code a b 0 i := by
  by_cases left : i < 256
  · have matchRow : digit (joined (rows a) (rows b)) i = digit (rows a) i :=
      key_on_first (k := 1) (by omega)
    simpa only [ReadWindow, Nat.zero_add, if_pos left] using matchRow.trans (valid a i left)
  · have exactIndex : i = 256+(i-256) := by omega
    have matchRow : digit (joined (rows a) (rows b)) i = digit (rows b) (i-256) := by
      calc
        digit (joined (rows a) (rows b)) i =
          digit (joined (rows a) (rows b)) (256+(i-256)) :=
            congrArg (digit (joined (rows a) (rows b))) exactIndex
        _ = _ := key_on_second (k := 1) (fit a)
    simpa only [ReadWindow, Nat.zero_add, if_neg left] using matchRow.trans (valid b _ (by omega))

def possible {α : Type} (rows : α → Nat) (index : α → Nat → Nat → Nat)
    (a b : α) (start length pos k : Nat) : Bool :=
  k ≤ 11 && matePossible (query rows index a b (start+pos) k) start length pos k

/-- For the trace checker, long mates are separately excluded by the
phase-bucket certificate. -/
theorem possible_sound {α : Type} {rows : α → Nat} {index : α → Nat → Nat → Nat}
    {code : α → Nat → Nat} (rowFit : RowsFit rows) (digits : DigitsSound rows code)
    (complete : IndexSound rows index) (a b : α) {start length pos k : Nat}
    (total : start+length ≤ 512)
    (short : HasMate (ReadWindow code a b 0) start length pos k → k ≤ 11)
    (mate : HasMate (ReadWindow code a b 0) start length pos k) :
    possible rows index a b start length pos k = true := by
  have cap := short mate
  obtain ⟨positive, inRange, q, qFit, order, equal⟩ := mate
  have aligned : HasMate (digit (joined (rows a) (rows b))) start length pos k := by
    refine ⟨positive, inRange, q, qFit, order, ?_⟩
    intro j hj
    rw [digit_join rowFit digits a b (by omega), digit_join rowFit digits a b (by omega)]
    exact equal j hj
  have matchPossible := matePossible_sound (allQueries_sound rowFit complete a b) total aligned
  have supported : 0 < k ∧ k ≤ 11 := ⟨positive, cap⟩
  rw [allQueries, if_pos supported] at matchPossible
  simpa only [possible, cap, decide_true, Bool.true_and] using matchPossible

end Tangrams.MaskIndex

namespace Tangrams.MaskIndex
open Upper MateBounds Greedy

def natRangeAny (mask lo hi : Nat) : Bool :=
  decide ((mask >>> lo) % 2^(hi+1-lo) ≠ 0)

theorem natRangeAny_sound {mask lo hi q : Nat} (low : lo ≤ q) (high : q ≤ hi)
    (bit : mask.testBit q = true) : natRangeAny mask lo hi = true := by
  apply decide_eq_true
  intro zero
  have h := congrArg (fun v : Nat => v.testBit (q-lo)) zero
  have inRange : q - lo < hi+1-lo := by omega
  have offset : lo+(q-lo) = q := by omega
  change ((mask >>> lo) % 2^(hi+1-lo)).testBit (q-lo) = (0 : Nat).testBit (q-lo) at h
  simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, inRange, offset, bit] at h

def fastPossible {α : Type} (rows : α → Nat) (index : α → Nat → Nat → Nat)
    (a b : α) (start length pos k : Nat) : Bool :=
  let mask := queryRaw rows index a b (start+pos) k
  k ≤ 11 && ((k ≤ pos && natRangeAny mask start (start+(pos-k))) ||
    natRangeAny mask (start+pos+k) (start+(length-k)))

theorem fastPossible_sound {α : Type} {rows : α → Nat} {index : α → Nat → Nat → Nat}
    {code : α → Nat → Nat} (rowFit : RowsFit rows) (digits : DigitsSound rows code)
    (complete : IndexSound rows index) (a b : α) {start length pos k : Nat}
    (total : start+length ≤ 512)
    (short : HasMate (ReadWindow code a b 0) start length pos k → k ≤ 11)
    (mate : HasMate (ReadWindow code a b 0) start length pos k) :
    fastPossible rows index a b start length pos k = true := by
  have cap := short mate
  obtain ⟨positive, inRange, q, qFit, order, equal⟩ := mate
  have aligned : EqualWindows (digit (joined (rows a) (rows b))) (start+pos) (start+q) k := by
    intro j hj
    rw [digit_join rowFit digits a b (by omega), digit_join rowFit digits a b (by omega)]
    exact equal j hj
  have qInside : start+q < 512 := by omega
  have matchBit := query_sound rowFit complete a b (start+pos) (start+q) k qInside
    (by omega) positive cap aligned
  simp only [query, BitVec.getLsbD_ofNat, qInside, decide_true, Bool.true_and] at matchBit
  rcases order with right | left
  · have hit := natRangeAny_sound (lo := start+pos+k) (hi := start+(length-k))
      (q := start+q) (by omega) (by omega) matchBit
    simp [fastPossible, hit, cap]
  · have hit := natRangeAny_sound (lo := start) (hi := start+(pos-k))
      (q := start+q) (by omega) (by omega) matchBit
    simp [fastPossible, hit, cap, show k ≤ pos by omega]

end Tangrams.MaskIndex

namespace Tangrams.MaskIndex
open Upper

theorem rawBit_sound {α : Type} {rows : α → Nat} {index : α → Nat → Nat → Nat}
    {code : α → Nat → Nat} (rowFit : RowsFit rows) (digits : DigitsSound rows code)
    (complete : IndexSound rows index) (a b : α) {p q k : Nat}
    (pFit : p+k ≤ 512) (qFit : q+k ≤ 512) (positive : 0 < k) (small : k ≤ 11)
    (equal : EqualWindows (ReadWindow code a b 0) p q k) :
    (queryRaw rows index a b p k).testBit q = true := by
  have aligned : EqualWindows (digit (joined (rows a) (rows b))) p q k := by
    intro j hj
    rw [digit_join rowFit digits a b (by omega), digit_join rowFit digits a b (by omega)]
    exact equal j hj
  have qInside : q < 512 := by omega
  have matchBit := query_sound rowFit complete a b p q k qInside qFit positive small aligned
  simpa only [query, BitVec.getLsbD_ofNat, qInside, decide_true, Bool.true_and] using matchBit

end Tangrams.MaskIndex
