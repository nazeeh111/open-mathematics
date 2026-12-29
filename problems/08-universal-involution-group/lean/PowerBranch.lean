import PowerIdeal

/-!
A short decision tree on initial input coordinates. At a leaf a new
row is proved to follow from earlier rows by linear combination after
substitution. The comparison is made on the complete unary grid.
-/

namespace UniversalInvolutionGroup.PC.Power.Ideal

open Grid

structure Fix where
  depth : Nat
  value : Nat

def specialize (b : Fix) (x : Vector) : Vector :=
  fun i => if i.val < b.depth then b.value.testBit i.val else x i

def fixedCols (b : Fix) (a : Cols) (width : Nat) : Cols :=
  fun i => if i.val < b.depth then
    (if b.value.testBit i.val then 2^width - 1 else 0) else a i

theorem fix_bit (a : Cols) (width k : Nat) (hk : k < width) (b : Fix) :
    bit (fixedCols b a width) k = specialize b (bit a k) := by
  funext i
  by_cases h : i.val < b.depth
  · by_cases e : b.value.testBit i.val = true <;>
      simp [bit, fixedCols, specialize, h, e, Nat.testBit_two_pow_sub_one, hk]
  · simp [bit, fixedCols, specialize, h]

theorem specialized {d : Nat} {f : Vector → Bool}
    (hf : Form table.weight d f) (b : Fix) :
    Form table.weight d (fun x => f (specialize b x)) := by
  refine hf.pull (specialize b) ?_
  intro i
  by_cases h : i.val < b.depth
  · cases e : b.value.testBit i.val <;> simp only [readVar,specialize,if_pos h,e]
    · exact .zero _
    · exact .lift .one (Nat.zero_le _)
  · simp only [readVar,specialize,if_neg h]
    exact .var i

abbrev Basis := Nat → Row

def valid (s : Row) : Bool := degree s ≤ 9 && regular s

def comb (x : Vector) (r : Basis) : List Nat → Bool
  | [] => false
  | i :: t => row x (r i) ^^ comb x r t

def packComb (a : Cols) (r : Basis) : List Nat → Nat
  | [] => 0
  | i :: t => packed a (r i) ^^^ packComb a r t

def ValidBase (r : Basis) : Prop := ∀ i, valid (r i) = true

theorem valid_parts {s : Row} (h : valid s = true) :
    degree s ≤ 9 ∧ regular s = true := by
  simpa only [valid, Bool.and_eq_true, decide_eq_true_eq] using h

theorem comb_degree {r : Basis} (ok : ValidBase r) (s : List Nat) :
    Form table.weight 9 (fun x => comb x r s) := by
  induction s with
  | nil => exact .zero _
  | cons i s ih => exact .xor (.lift (row_degree _) (valid_parts (ok i)).1) ih

theorem comb_bit (a : Cols) {r : Basis} (ok : ValidBase r) (s : List Nat) (k : Nat) :
    (packComb a r s).testBit k = comb (bit a k) r s := by
  induction s with
  | nil => simp [packComb,comb]
  | cons i s ih =>
    rw [packComb,Nat.testBit_xor,packed_bit _ _ _ (valid_parts (ok i)).2,ih]
    rfl

variable {A : Type} {C : Coordinates table A} {r : Basis}

theorem comb_zero (h : ∀ i, Vanishes C (r i)) (x : Vector)
    (hx : Compatible marksBefore x) (root : IsRoot C x) (s : List Nat) :
    comb x r s = false := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [comb,h i x hx root,ih]

def LeafOK (a : Cols) (width : Nat) (base : Basis) (s : Row) (b : Fix) (why : List Nat) :=
  let z := fixedCols b a width
  packed z s == packComb z base why

theorem leaf_sound {a : Cols} {width : Nat}
    (spans : ∀ x, Compatible marksBefore x → charge table.weight x letters ≤ 9 →
      ∃ k < width, bit a k = x)
    (hr : ValidBase r) (hz : ∀ i, Vanishes C (r i)) {s : Row} (hs : valid s = true)
    (b : Fix) (why : List Nat) (he : LeafOK a width r s b why = true)
    {x : Vector} (hx : Compatible marksBefore x) (root : IsRoot C x) (fix : specialize b x = x) :
    row x s = false := by
  have eq : packed (fixedCols b a width) s = packComb (fixedCols b a width) r why :=
    beq_iff_eq.mp he
  have hgrid (z : Vector) (cz : Compatible marksBefore z)
      (wz : charge table.weight z letters ≤ 9) :
      row (specialize b z) s = comb (specialize b z) r why := by
    obtain ⟨k,hk,rfl⟩ := spans z cz wz
    rw [← fix_bit a width k hk, ← packed_bit _ _ _ (valid_parts hs).2, eq,comb_bit _ hr]
  have h := sparse_interpolation (P := Compatible marksBefore)
    (fun _ z e => e.down z) letters nd_letters
    (specialized (.lift (row_degree s) (valid_parts hs).1) b)
    (specialized (comb_degree hr why) b) hgrid x hx
  simp only [fix, comb_zero hz x hx root] at h
  exact h

#print axioms leaf_sound

/-- The case corresponding to the first nonzero coordinate or,
at the last index, the all-zero prefix. -/
def caseAt (limit j : Nat) : Fix :=
  if j < limit then ⟨j+1,2^j⟩ else ⟨limit,0⟩

theorem first_case (x : Vector) (limit : Nat) :
    ∃ j, j ≤ limit ∧ specialize (caseAt limit j) x = x := by
  have first (m : Nat) :
      (∀ i : Index, i.val < m → x i = false) ∨
      ∃ j : Index, j.val < m ∧ x j = true ∧ ∀ i : Index, i.val < j.val → x i = false := by
    induction m with
    | zero => left; intro i h; omega
    | succ m ih =>
      rcases ih with none | ⟨j,hj,on,pre⟩
      · by_cases pos : ∃ j : Index, j.val = m ∧ x j = true
        · obtain ⟨j,hj,on⟩ := pos
          exact .inr ⟨j, by omega,on, fun i hi => none i (by omega)⟩
        · left
          intro i hi
          by_cases h : i.val < m
          · exact none i h
          · exact Bool.eq_false_iff.mpr (fun p => pos ⟨i,by omega,p⟩)
      · exact .inr ⟨j, by omega,on,pre⟩
  rcases first limit with none | ⟨j,hj,on,pre⟩
  · refine ⟨limit,Nat.le_refl _,?_⟩
    funext i
    by_cases hi : i.val < limit
    · simp [specialize, caseAt, hi, none i hi]
    · simp [specialize, caseAt, hi]
  · refine ⟨j.val,Nat.le_of_lt hj,?_⟩
    funext i
    by_cases hi : i.val < j.val+1
    · by_cases eq : i = j
      · subst i; simp [specialize,caseAt,hj,on,Nat.testBit_two_pow]
      · have ne : j.val ≠ i.val := fun e => eq (Fin.ext e.symm)
        simp [specialize,caseAt,hj,hi,Nat.testBit_two_pow,ne,pre i (by omega)]
    · simp [specialize, caseAt,hj,hi]

def enough (a : Cols) (width : Nat) (base : Basis) (s : Row) (limit : Nat)
    (proofs : Nat → List Nat) : Bool :=
  valid s && (List.range (limit + 1)).all
    (fun j => LeafOK a width base s (caseAt limit j) (proofs j))

theorem enough_sound {a : Cols} {width : Nat}
    (spans : ∀ x, Compatible marksBefore x → charge table.weight x letters ≤ 9 →
      ∃ k < width, bit a k = x)
    (hr : ValidBase r) (hz : ∀ i, Vanishes C (r i)) {s : Row} {limit : Nat}
    {proofs : Nat → List Nat} (ok : enough a width r s limit proofs = true) :
    Vanishes C s := by
  intro x hx root
  obtain ⟨j,hj,e⟩ := first_case x limit
  simp only [enough,Bool.and_eq_true] at ok
  obtain ⟨hs,all⟩ := ok
  exact leaf_sound spans hr hz hs _ _
    (List.all_eq_true.mp all j (List.mem_range.mpr (by omega))) hx root e

#print axioms enough_sound

end UniversalInvolutionGroup.PC.Power.Ideal
