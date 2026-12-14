import BitRead
import FormulaTape

/-! A flat input encoding of signed triples. The header is d ones
and a zero. Each subsequent record contains a sign followed by d
little-endian name bits, with zero padding. The width need not be
minimal. This development places no numeric bound on a name in
terms of the number of clauses. -/
namespace ThreeRows.Bounded.Bits
open Source Columns

structure Packed where
  src : Input
  width : Nat
  fits : ∀ j a, (raw src j a).1 < 2^width

private theorem cons (x : Clause) (s : Input) :
    names (x::s) = ((List.finRange 3).map fun i => (x.get i).1) ++ names s := by
  unfold names
  rw [show List.finRange (x::s).length = (0 : Fin (s.length+1)) :: (List.finRange s.length).map Fin.succ from List.finRange_succ,
    List.flatMap_cons,List.flatMap_map]
  rfl

/-- Lookup in the actual flattened occurrence list. -/
theorem name_at (s : Input) (j a : Nat) (hj : j < s.length) (ha : a < 3) :
    (names s)[3*j+a]? = some (raw s j a).1 := by
  induction s generalizing j with
  | nil => contradiction
  | cons x s ih =>
    rw [cons]
    have len : ((List.finRange 3).map fun i => (x.get i).1).length = 3 := by simp
    cases j with
    | zero =>
      rw [List.getElem?_append_left (by rw [len]; omega)]
      simp [raw,ha,literal, List.getElem?_eq_getElem]
    | succ j =>
      have h : j < s.length := by simpa using hj
      rw [List.getElem?_append_right (by rw [len]; omega),len,
        show 3*(j+1)+a-3 = 3*j+a by omega,ih j h]
      simp [raw,ha,h,literal]

def record (f : Packed) (k j : Nat) : Bool :=
  let lit := raw f.src (k/3) (k%3)
  if j = 0 then lit.2 else lit.1.testBit (j-1)

def encode (f : Packed) : Word :=
  Array.ofFn fun i : Fin ((f.width+1)*(3*f.src.length+1)) =>
    let j := i.val/(f.width+1)
    if j = 0 then decide (i.val < f.width)
    else record f (j-1) (i.val%(f.width+1))

theorem size (f : Packed) : (encode f).size = (f.width+1)*(3*f.src.length+1) := by
  simp [encode]

theorem bound (f : Packed) : f.width < (encode f).size := by
  rw [size, Nat.mul_succ]
  omega

theorem header (f : Packed) (i) (h : i ≤ f.width) :
    digit (encode f) i = if i < f.width then 1 else 0 := by
  rw [in_range (Nat.lt_of_le_of_lt h (bound f))]
  have e := Nat.div_eq_of_lt (show i < f.width+1 by omega)
  simp [encode,e]
  split <;> simp_all

theorem entry (f : Packed) (k j : Nat) (hk : k < 3*f.src.length) (hj : j ≤ f.width) :
    digit (encode f) ((f.width+1)*(k+1)+j) = (record f k j).toNat := by
  let n := f.width+1
  have h : n*(k+1)+j < (encode f).size := by
    rw [size]
    calc
      _ < n*(k+1)+n := Nat.add_lt_add_left (show j < n by unfold n; omega) _
      _ = n*(k+1+1) := (Nat.mul_succ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left n (by omega)
  have low : j < f.width+1 := by omega
  rw [in_range h]
  simp [encode,n,Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt low, Nat.mod_eq_of_lt low]

theorem sign (f : Packed) (j a : Nat) (hj : j < f.src.length) (ha : a < 3) :
    digit (encode f) ((f.width+1)*(3*j+a+1)+0) = (raw f.src j a).2.toNat := by
  rw [entry f _ _ (by omega) (by omega)]
  simp [record, Nat.mul_add_div (by decide : 0 < 3),Nat.div_eq_of_lt ha,Nat.mod_eq_of_lt ha]

theorem part (f : Packed) (j a i : Nat) (hj : j < f.src.length)
    (ha : a < 3) (hi : i < f.width) :
    digit (encode f) ((f.width+1)*(3*j+a+1)+(i+1)) =
      ((raw f.src j a).1.testBit i).toNat := by
  rw [entry f _ _ (by omega) (by omega)]
  simp [record, Nat.mul_add_div (by decide : 0 < 3),Nat.div_eq_of_lt ha,Nat.mod_eq_of_lt ha]

theorem prefix_count (f : Packed) :
    sums (fun i => flag (¬ ∃ j, j < i+1 ∧ digit (encode f) j = 0)) (encode f).size =
      f.width := by
  refine (sums_eq _ _ (fun i => flag (i < f.width)) ?_).trans ?_
  · intro i _
    apply congrArg flag
    apply propext
    constructor
    · intro h
      apply Nat.lt_of_not_ge
      intro k
      exact h ⟨f.width,by omega,by simp [header f _ (Nat.le_refl _)]⟩
    · rintro h ⟨j,hj,h0⟩
      rw [header f j (by omega),if_pos (by omega)] at h0
      contradiction
  · rw [count_lt,Nat.min_eq_left (Nat.le_of_lt (bound f))]

theorem count (f : Packed) : ((encode f).size/(f.width+1)-1)/3 = f.src.length := by
  rw [size,Nat.mul_div_cancel_left _ (Nat.succ_pos _),Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

private theorem high {n d i : Nat} (h : n < 2^d) (hi : d ≤ i) :
    n.testBit i = false := by
  have l := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  simp [Nat.testBit_to_div_mod,Nat.div_eq_of_lt l]

theorem equal_bits {u v d : Nat} (hu : u < 2^d) (hv : v < 2^d) :
    (∀ i, i < d → (u.testBit i).toNat = (v.testBit i).toNat) ↔ u = v := by
  constructor
  · intro e
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i < d
    · have q := e i h
      cases hu' : u.testBit i <;> cases hv' : v.testBit i <;> simp_all
    · rw [high hu (by omega),high hv (by omega)]
  · rintro rfl i _
    rfl

theorem match_iff (f : Packed) (j a k : Nat) :
    (k < 3*f.src.length ∧ ∀ i, i < f.width →
       ((raw f.src (k/3) (k%3)).1.testBit i).toNat = ((raw f.src j a).1.testBit i).toNat) ↔
       (names f.src)[k]? = some (raw f.src j a).1 := by
  rw [equal_bits (f.fits _ _) (f.fits _ _)]
  by_cases hk : k < 3*f.src.length
  · have eq := name_at f.src (k/3) (k%3) (by omega) (by omega)
    rw [Nat.div_add_mod] at eq
    simp [hk,eq]
  · rw [List.getElem?_eq_none (by rw [Source.size]; omega)]
    simp [hk]

end ThreeRows.Bounded.Bits
