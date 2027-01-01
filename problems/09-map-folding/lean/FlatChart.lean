import TwoRows

/-!
# A flat, bounded representation of the two-row chart

All six answers at an interval fit in one number below 64. Store them
at address length * (L+1) + start, where L is the doubled tape length.
A second array stores a nonnegative code for each signed prefix sum.

The two arrays are built directly. The unbounded mathematical table and
the signed prefix array appear in the proof of the invariant, never as
inputs to the compact recognizer.
-/
namespace Morgan.Chart.Flat
open ThreeRows.Bounded.Bits ThreeRows.Rectangles Packed

/-! ## Six flags per address -/

abbrev Cell := Fin 64
abbrev Memory := Array Cell

def triple (a : Answer) : Fin 8 :=
  ⟨a.bounded.toNat + 2*a.upper.toNat + 4*a.floor.toNat, by
    have b := Bool.toNat_le a.bounded
    have u := Bool.toNat_le a.upper
    have f := Bool.toNat_le a.floor
    omega⟩

def flags (n : Nat) : Answer :=
  ⟨n%2 == 1, n/2%2 == 1, n/4%2 == 1⟩

theorem flags_triple (a : Answer) : flags (triple a).val = a := by
  rcases a with ⟨b,u,f⟩
  cases b <;> cases u <;> cases f <;> rfl

def pack (a : Both) : Cell :=
  ⟨(triple a.forward).val + 8*(triple a.reversed).val, by
    have x := (triple a.forward).isLt
    have y := (triple a.reversed).isLt
    omega⟩

def unpack (v : Cell) : Both := ⟨flags (v.val%8), flags (v.val/8)⟩

theorem unpack_pack (a : Both) : unpack (pack a) = a := by
  have x := (triple a.forward).isLt
  have h : (pack a).val%8 = (triple a.forward).val ∧
      (pack a).val/8 = (triple a.reversed).val := by
    simp only [pack]
    omega
  rw [unpack,h.1,h.2,flags_triple,flags_triple]

/-! ## Biased prefix sums

A prefix of length d has signed sum between -d and d. Adding L lets us
store all prefixes as numbers from 0 to 2L. No modular wrap is used on
the actual prefixes, and both orientations test equality of these codes.
-/

abbrev Code (L : Nat) := Fin (2*L+1)

def encode (L : Nat) (x : State) : Code L :=
  ⟨((L:Int) + x.sum).toNat % (2*L+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def stream (t : Tape) (L : Nat) : Nat → State × Array (Code L)
  | 0 => let a : State := ⟨true,0⟩
         (a,#[encode L a])
  | d+1 =>
    let p := stream t L d
    let a := p.1.advance (t d)
    (a,p.2.push (encode L a))

theorem streamed (t : Tape) (L d : Nat) :
    (stream t L d).1 = (totals t d)[d]! ∧
    (stream t L d).2 = (totals t d).map (encode L) := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    rw [stream,totals]
    simp only [ih.1,ih.2,Array.map_push]
    have h := totals_size t d
    rw [getElem!_pos _ (d+1) (by simp [h]), Array.getElem_push, dif_neg (by omega)]
    exact ⟨rfl,trivial⟩

theorem prefix_bound (t : Tape) (L i : Nat) :
    -(L:Int) ≤ (totals t L)[i]!.sum ∧ (totals t L)[i]!.sum ≤ L := by
  by_cases h : i ≤ L
  · rw [totals_read t L i h]
    have b := flow_bound (segment t 0 i) true
    simp only [segment,List.length_range',List.length_map] at b
    simp only [status,segment]
    omega
  rw [getElem!_neg _ _ (by rw [totals_size]; omega)]
  change -(L:Int) ≤ 0 ∧ (0:Int) ≤ L
  omega

def codes (t : Tape) (L : Nat) := (stream t L L).2

def value {L : Nat} (a : Array (Code L)) (i : Nat) :=
  a[i]?.getD (encode L default)

theorem prefix_read (t : Tape) (L i : Nat) :
    (value (codes t L) i).val = ((L:Int) + (totals t L)[i]!.sum).toNat := by
  have e : value (codes t L) i = encode L (totals t L)[i]! := by
    rw [value,codes,(streamed t L L).2]
    by_cases h : i < (totals t L).size
    · rw [getElem?_pos _ _ (by simpa using h), getElem!_pos (totals t L) i h]
      simp [Array.getElem_map]
    rw [getElem?_neg _ _ (by simpa using h), getElem!_neg (totals t L) i h]
    rfl
  rw [e]
  have h := prefix_bound t L i
  change ((L:Int) + (totals t L)[i]!.sum).toNat % (2*L+1) = _
  exact Nat.mod_eq_of_lt (by omega)

def equalEnds {L : Nat} (a : Array (Code L)) (s : Slice) : Bool :=
  value a s.lo == value a (s.lo+s.len)

theorem prefix_correct (t : Tape) (L : Nat) :
    equalEnds (codes t L) = balanced (totals t L) := by
  funext s
  apply Bool.eq_iff_iff.mpr
  rw [equalEnds,balanced,beq_iff_eq,beq_iff_eq,Fin.ext_iff,prefix_read,prefix_read]
  have l := prefix_bound t L s.lo
  have r := prefix_bound t L (s.lo+s.len)
  omega

/-! ## A row-major memory invariant

Every read, including the default at an unused address, agrees with
the nested table. In particular no start position beyond L can alias
an interval of a different length.
-/

def address (L i j : Nat) := i*(L+1)+j

theorem address_lt {L n i j : Nat} (u : i<n) (v : j≤L) :
    address L i j < n*(L+1) := by
  have a := Nat.mul_le_mul_right (L+1) (show i+1≤n from u)
  rw [Nat.succ_mul] at a
  unfold address
  omega

structure Stores (L : Nat) (q : Memory) (b : Rows) : Prop where
  size : q.size = b.size*(L+1)
  width : ∀ i, i<b.size → b[i]!.size=L+1
  entry : ∀ i j, i<b.size → j≤L → q[address L i j]! = pack b[i]![j]!

def read (L : Nat) (q : Memory) (i j : Nat) : Both :=
  if j≤L then unpack (q[address L i j]?.getD 0) else default

variable {L : Nat} {q : Memory} {b : Rows}

theorem Stores.read_eq (r : Stores L q b) (i j : Nat) : read L q i j = b[i]![j]! := by
  by_cases hi : i<b.size
  · by_cases hj : j≤L
    · have z : address L i j < q.size := r.size ▸ address_lt hi hj
      rw [read,if_pos hj,getElem?_pos q _ z]
      have e := r.entry i j hi hj
      rw [getElem!_pos q _ z] at e
      simp only [Option.getD_some,e,unpack_pack]
    rw [read,if_neg hj,getElem!_neg b[i]! j (by rw [r.width i hi]; omega)]
  rw [getElem!_neg b i hi]
  have a := Nat.mul_le_mul_right (L+1) (show b.size≤i by omega)
  have z : ¬address L i j < q.size := by rw [r.size,address]; omega
  rw [read,getElem?_neg q _ z]
  split <;> rfl

theorem Stores.push (r : Stores L q b) (row : Array Both) (w : row.size=L+1) :
    Stores L (q ++ row.map pack) (b.push row) := by
  constructor
  · simp only [Array.size_append,Array.size_map,r.size,w,Array.size_push,Nat.succ_mul]
  · intro i hi
    rw [getElem!_pos (b.push row) i hi, Array.getElem_push]
    split
    next h => simpa only [getElem!_pos b i h] using r.width i h
    exact w
  intro i j hi hj
  rw [getElem!_pos (b.push row) i hi, Array.getElem_push]
  have z : address L i j < (q ++ row.map pack).size := by
    have h := address_lt hi hj
    simpa only [Array.size_append,Array.size_map,r.size,w,Array.size_push,Nat.succ_mul] using h
  rw [getElem!_pos (q ++ row.map pack) (address L i j) z]
  split
  next h =>
    have u : address L i j < q.size := by rw [r.size]; exact address_lt h hj
    rw [Array.getElem_append_left u]
    simpa only [getElem!_pos b i h, getElem!_pos q (address L i j) u] using r.entry i j h hj
  next h =>
    have e : i=b.size := by rw [Array.size_push] at hi; omega
    have u : q.size ≤ address L i j := by rw [r.size,address,e]; omega
    have v : address L i j - q.size=j := by rw [r.size,address,e]; omega
    rw [Array.getElem_append_right u,Array.getElem_map]
    simp only [v,getElem!_pos row j (by omega)]

/-! ## Executing the same rules with bounded entries -/

def lookup (L : Nat) (q : Memory) (s : Slice) : Answer :=
  let a := read L q s.len s.lo
  if s.back then a.reversed else a.forward

def inside (L : Nat) (q : Memory) (s : Slice) : Bool := (lookup L q s).bounded

def outside (L : Nat) (q : Memory) (p : Bool) (s : Slice) : Bool :=
  if p then (lookup L q s).floor else (lookup L q s).upper

theorem Stores.inside_eq (r : Stores L q b) : inside L q = bounded b := by
  funext s
  simp only [inside,lookup,r.read_eq,bounded,fetch]

theorem Stores.outside_eq (r : Stores L q b) : outside L q = exterior b := by
  funext p s
  simp only [outside,lookup,r.read_eq,exterior,fetch]

def solve (t : Tape) (Z : Test) (L : Nat) (q : Memory) (s : Slice) : Answer :=
  ⟨cap t Z (inside L q) s,
   parts t Z (inside L q) (outside L q false) false s,
   parts t Z (inside L q) (outside L q true) true s⟩

def row (t : Tape) (Z : Test) (L n : Nat) (q : Memory) : Memory :=
  Array.ofFn fun i : Fin (L+1) =>
    if i.val+n≤L then
      pack ⟨solve t Z L q ⟨i.val,n,false⟩,solve t Z L q ⟨i.val,n,true⟩⟩
    else pack default

theorem Stores.row_eq (r : Stores L q b) (t : Tape) (Z : Test) (n : Nat) :
    row t Z L n q = (fillRow t Z L n b).map pack := by
  apply Array.ext
  · simp [row,fillRow]
  intro i hi _
  simp only [row,fillRow,Array.getElem_map,Array.getElem_ofFn,solve,r.inside_eq,
    r.outside_eq,answer]
  split <;> rfl

def build (t : Tape) (Z : Test) (L : Nat) : Nat → Memory
  | 0 => #[]
  | n+1 =>
    let q := build t Z L n
    q ++ row t Z L n q

theorem invariant (t : Tape) (Z : Test) (L n : Nat) :
    Stores L (build t Z L n) (tabulate t Z L n) := by
  induction n with
  | zero =>
    simp only [build,tabulate]
    constructor
    · simp
    · simp
    · simp
  | succ n ih =>
    rw [build,tabulate,ih.row_eq]
    exact ih.push _ (row_size _ _ _ _ _)

def memory (t : Tape) (L n : Nat) := build t (equalEnds (codes t L)) L n

theorem represents (t : Tape) (L n : Nat) :
    Stores L (memory t L n) (table t L n) := by
  rw [memory,prefix_correct]
  exact invariant _ _ _ _

def splitAt (t : Tape) (L : Nat) (q : Memory) (s : Slice) : Bool :=
  scan s.len fun k =>
    (s.letter t k == 3) && outside L q false (s.take k) &&
      outside L q true (s.drop (k+1))

def first (w : Word) (L : Nat) (q : Memory) (k : Nat) : Bool :=
  (symbol w k == 3) && (go w k == 1) &&
    splitAt (letters w) L q ⟨k+1,2*columns w-1,false⟩

theorem Stores.cuts (r : Stores L q b) (w : Word) : first w L q = cut w b := by
  funext k
  simp only [first,splitAt,r.outside_eq,cut,divided]

def decideMap (w : Word) : Bool :=
  if localTest w then
    let m := 2*columns w
    let q := memory (letters w) (2*m) m
    scan m (first w (2*m) q)
  else false

theorem same_answer (w : Word) : decideMap w = accepts w := by
  simp only [decideMap,accepts,(represents _ _ _).cuts]

theorem correct (w : Word) : decideMap w = true ↔ TwoRows.paperLanguage 2 w := by
  rw [same_answer,TwoRows.finite_decision]

/-! ## Size of the payload and of an address

The sizes count data in the two arrays. Evaluation stacks, array
headers and the allocator of a particular runtime are not modeled.
-/

theorem sizes (t : Tape) (L n : Nat) :
    (memory t L n).size = n*(L+1) ∧ (codes t L).size = L+1 := by
  rw [(represents t L n).size,table,rows_size,codes,(streamed t L L).2,
    Array.size_map,totals_size]
  exact ⟨rfl,rfl⟩

theorem payload (w : Word) :
    let n := columns w
    let m := 2*n
    let t := letters w
    (memory t (2*m) m).size + (codes t (2*m)).size = 8*n^2+6*n+1 := by
  dsimp only
  rw [(sizes _ _ _).1,(sizes _ _ 0).2,Nat.pow_two]
  simp only [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc 2 2,
    Nat.mul_mul_mul_comm 2 (columns w) (2*2) (columns w)]
  omega

/-- If the positive width n fits in k bits, 2k+4 bits suffice for
    the combined address space, the six flags and the biased sums. -/
theorem word_bound {n k : Nat} (p : 0<n) (h : n < 2^k) :
    8*n^2+6*n+1 < 2^(2*k+4) ∧ 64 ≤ 2^(2*k+4) ∧ 8*n+1 ≤ 2^(2*k+4) := by
  have a := Nat.mul_le_mul h h
  have v : 2 ≤ 2^k := by omega
  have b := Nat.mul_le_mul v v
  rw [Nat.pow_add,Nat.mul_comm 2 k,Nat.pow_mul,Nat.pow_two,Nat.pow_two]
  simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at a
  omega

/-- Place the prefix array immediately after the chart. Both address
    ranges and every stored value fit the indicated word width. -/
theorem layout (w : Word) (ok : localTest w) :
    let n := columns w
    let m := 2*n
    let L := 2*m
    let limit := 2^(2*(n.log2+1)+4)
    let q := memory (letters w) L m
    let a := codes (letters w) L
    q.size + a.size = 8*n^2+6*n+1 ∧ q.size + a.size < limit ∧
      (∀ i j, i<m → j≤L → address L i j < q.size) ∧
      (∀ j, j≤L → q.size+j < q.size+a.size) ∧
      (∀ v : Cell, v.val < limit) ∧ (∀ v : Code L, v.val < limit) := by
  have pos := ((local_iff w).mp ok).1
  have h : columns w < 2^((columns w).log2+1) :=
    (Nat.log2_lt (by omega : columns w ≠ 0)).mp (Nat.lt_succ_self _)
  obtain ⟨size,flagsCount,sums⟩ := word_bound pos h
  dsimp only
  refine ⟨payload w,?_,?_,?_,?_,?_⟩
  · exact (payload w) ▸ size
  · intro i j hi hj
    rw [(sizes _ _ _).1]
    exact address_lt hi hj
  · intro j hj
    rw [(sizes _ _ 0).2]
    omega
  · exact fun v => Nat.lt_of_lt_of_le v.isLt flagsCount
  · intro v
    apply Nat.lt_of_lt_of_le v.isLt
    omega

#print axioms correct
#print axioms layout
#print axioms payload
#print axioms word_bound
end Morgan.Chart.Flat
