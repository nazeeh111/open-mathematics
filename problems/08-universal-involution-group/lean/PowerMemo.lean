import PowerGrouped

/-!
The same square relations occur in many high-weight equations.
Remember the degree and the two projections of each frequent row.
The following proof works with an arbitrary table once every one
of its 512 entries is checked against the original functions.
-/

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete.Cache

open Grid Batch

structure Sheet where
  grade : Nat
  first : Nat
  second : Nat
  deriving DecidableEq

def measureRow (a : Two → Nat) (s : Row) : Sheet :=
  ⟨degree s, packed (project a false) s, packed (project a true) s⟩

def mask (c : Sheet) (b : Bool) := if b then c.second else c.first

theorem mask_eq (a : Two → Nat) (s : Row) (b : Bool) :
    mask (measureRow a s) b = packed (project a b) s := by
  cases b <;> rfl

/-- Frequently used multipliers in the byte encoding of PowerCodec.
The choice only affects speed. Other monomials carry their literal code. -/
def popular : Nat → Nat := powerTable% [
  0x504, 0x503, 0x602, 0xa02, 0x901, 0x804, 0x604, 0x801,
  0x703, 0x702, 0x903, 0xa01, 0xa03, 0x603, 0xb04, 0x802,
  0x502, 0xe04, 0x501, 0x4, 0x904, 0xa04, 0x803, 0x601,
  0xc03, 0x2, 0x902, 0x704, 0x3, 0x1201, 0xd02, 0x807,
  0x1001, 0xf03, 0x1, 0x906, 0xa05, 0x1102, 0x806, 0x605,
  0x905, 0xa09, 0x908, 0x1004, 0x805, 0xa08, 0xb03, 0xa06,
  0x701, 0x706, 0x907, 0xa07, 0xc04, 0xd04, 0x705, 0xe02,
  0x1103, 0xb01, 0x1002, 0x1203, 0xc01, 0xf02, 0x1204, 0x1504,
  0xd01, 0xe01, 0x1704, 0xe03, 0x1003, 0x1202, 0x6, 0xd03,
  0xc02, 0xc0a, 0x9, 0xb02, 0xd09, 0x1104, 0xd08, 0x1101,
  0xb09, 0xf04, 0xe07, 0xf0a, 0x1007, 0xf01, 0x8, 0xb0a,
  0x5, 0xa, 0xe09, 0x1005, 0xc06, 0xd05, 0x1206, 0xb07,
  0xf08, 0x1108, 0x1b04, 0x2004, 0x1e04, 0x1e03, 0xc08, 0x1a02,
  0x1e02, 0x1006, 0x1a04, 0xf06, 0x2003, 0x1503, 0xe0a, 0x1b02,
  0x2001, 0x90703, 0xa0702, 0x1205, 0x1a03, 0xa0504, 0xa0602, 0x1105,
  0x90503, 0x1501, 0x80604, 0x7, 0x1702, 0x70503, 0x80504, 0x60504]

def atom (i : Nat) : Mon :=
  let x := if i < 128 then popular i else i-128
  coord (x%256-1) :: readMon 4 (x >>> 8)

def source (i : Nat) : Row :=
  if i < 384 then rows i else [atom (i-384)]

abbrev Table := Nat → Sheet

def compare (T : Table) (i : Nat) := decide (T i = measureRow binary (source i))
def Valid (T : Table) : Prop := ∀ i < 512, compare T i = true

def seed (T : Table) (n : Nat) :=
  if n < 384 then T n else measureRow binary (rows n)

def factor (T : Table) (j : Nat) :=
  if j < 128 then T (384+j) else measureRow binary [atom j]

variable {T : Table}

theorem seed_eq (h : Valid T) (i : Nat) :
    seed T i = measureRow binary (rows i) := by
  unfold seed
  split
  next hi =>
    have e : T i = measureRow binary (source i) := of_decide_eq_true (h i (by omega))
    simpa only [source,if_pos hi] using e
  next => rfl

theorem factor_eq (h : Valid T) (j : Nat) :
    factor T j = measureRow binary [atom j] := by
  unfold factor
  split
  next hj =>
    have e : T (384+j) = measureRow binary (source (384+j)) :=
      of_decide_eq_true (h _ (by omega))
    simpa only [source,if_neg (by omega : ¬ 384+j < 384),Nat.add_sub_cancel_left] using e
  next => rfl

def grade (T : Table) : List Nat → Nat
  | [] => 0
  | j :: s => max (factor T j).grade (grade T s)

theorem grade_eq (h : Valid T) (l : List Nat) : grade T l = degree (l.map atom) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [grade,ih,factor_eq h,measureRow,List.map_cons,degree,Nat.max_zero]

def coeff (T : Table) (b : Bool) : List Nat → Nat
  | [] => 0
  | j :: s => mask (factor T j) b ^^^ coeff T b s

theorem product_times (a : Cols) (m : Mon) (ne : m ≠ []) (z : Nat) :
    product a m &&& z = times a m z := by
  induction m with
  | nil => exact (ne rfl).elim
  | cons i l ih =>
    cases l with
    | nil => rfl
    | cons j l =>
      rw [product,times,Nat.and_assoc,ih (by simp)]

theorem coeff_eq (h : Valid T) (b : Bool) (z : Nat) (l : List Nat) :
    coeff T b l &&& z = Groups.multiply (project binary b) z (l.map atom) := by
  induction l with
  | nil => simp [coeff,Groups.multiply]
  | cons j l ih =>
    have hn : atom j ≠ [] := by simp only [atom,ne_eq,List.cons_ne_nil,not_false_eq_true]
    rw [coeff,Nat.and_xor_distrib_right,ih,factor_eq h,mask_eq,
      packed,packed,Nat.xor_zero,product_times _ _ hn,List.map_cons,Groups.multiply]

structure Line where
  side : Bool
  number : Nat
  factors : List Nat

def expand : List Line → Groups
  | [] => []
  | ⟨b,n,l⟩ :: t => ⟨b,n,l.map atom⟩ :: expand t

def within (T : Table) : List Line → Bool
  | [] => true
  | ⟨_,n,l⟩ :: t => (seed T n).grade + grade T l ≤ 10 && within T t

def evaluate (T : Table) : List Line → Nat
  | [] => 0
  | ⟨b,n,l⟩ :: t =>
    (coeff T (!b) l &&& mask (seed T n) b) ^^^ evaluate T t

theorem within_eq (h : Valid T) (s : List Line) :
    within T s = Groups.bounded rows (expand s) := by
  induction s with
  | nil => rfl
  | cons c t ih =>
    obtain ⟨b,n,l⟩ := c
    rw [within,seed_eq h,grade_eq h,ih,expand,Groups.bounded]
    rfl

theorem evaluate_eq (h : Valid T) (s : List Line) :
    evaluate T s = Groups.result binary rows (expand s) := by
  induction s with
  | nil => rfl
  | cons c t ih =>
    obtain ⟨b,n,l⟩ := c
    rw [evaluate,seed_eq h,mask_eq,coeff_eq h,ih,expand,Groups.result]

def test (T : Table) (i : Index) (s : List Line) :=
  within T s && evaluate T s == binarySquare i

theorem sound (h : Valid T) (i : Nat) (hi : i < 268) (s : List Line)
    (ok : test T ⟨i,hi⟩ s = true) : Certified i := by
  rw [test,within_eq h,evaluate_eq h] at ok
  exact certified_of_groups i hi (expand s) ok

#print axioms sound

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete.Cache
