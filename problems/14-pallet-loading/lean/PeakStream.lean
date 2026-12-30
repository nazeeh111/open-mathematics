import PeakFields
import PeakBinary
import PeakOptimal

/-! Read a single finite bit string. Five bits give the grid count.
Every grid stores x, y, width, height in this order, each unsigned
and most significant bit first. There are no padding bits. -/
namespace PalletLoading.Central.Stream
open Binary Grids

variable {W H a b n m d Q : ℕ}

def stride (W H : ℕ) := (digits W+digits H)+(digits W+digits H)

def record (g : Grid W H) : Bits (stride W H) :=
  glue (glue (field g.x) (field g.y)) (glue (field g.w) (field g.h))

def readGrid (W H : ℕ) (v : Bits (stride W H)) : Grid W H :=
  ⟨value (front (front v)),value (back (front v)),
   value (front (back v)),value (back (back v))⟩

theorem read_record (g : Grid W H) : readGrid W H (record g) = g := by
  simp only [readGrid,record,front_glue,back_glue,value_field]

theorem record_read (v : Bits (stride W H)) : record (readGrid W H v)=v := by
  simp only [readGrid,record,field_value,glue_parts]

def lengthOf (W H : ℕ) (k : BitVec 5) := 5 + k.toNat * stride W H

def pack (c : Code W H) : Bits (lengthOf W H c.size) :=
  glue (field c.size) (flatten (fun i => record (c.grid i)))

theorem length_eq (c : Code W H) : lengthOf W H c.size=c.bits := by
  unfold Code.bits lengthOf stride
  ring

/-- Zero extension makes the parser total even for malformed strings.
The subsequent test checks the exact length, including the header. -/
def bit (v : Bits m) (i : ℕ) := if h : i<m then v ⟨i,h⟩ else false

def header (v : Bits m) : BitVec 5 := value (fun i => bit v i.val)

def body (W H : ℕ) (k : BitVec 5) (v : Bits m) : Code W H :=
  ⟨k,fun i => readGrid W H (fun j => bit v (5+(j.val+stride W H*i.val)))⟩

def unpack (W H : ℕ) (v : Bits m) : Code W H := body W H (header v) v

theorem header_eq (v : Bits (5+m)) : header v=value (front (s:=m) v) := by
  unfold header
  congr 1
  funext i
  rw [bit,dif_pos (show i.val<5+m by omega)]
  rfl

theorem body_eq (k : BitVec 5) (v : Bits (lengthOf W H k)) :
    body W H k v = ⟨k,fun i => readGrid W H (row (back (r:=5) v) i)⟩ := by
  unfold body
  congr 1
  funext i
  congr 1
  funext j
  have inside : 5+(j.val+stride W H*i.val)<lengthOf W H k :=
    (Fin.natAdd 5 (finProdFinEquiv (i,j))).isLt
  rw [bit,dif_pos inside]
  rfl

theorem unpack_pack (c : Code W H) : unpack W H (pack c)=c := by
  have hd : header (pack c) = c.size := by
    rw [header_eq,pack,front_glue,value_field]
  unfold unpack
  rw [hd,body_eq]
  simp only [pack,back_glue,row_flatten,read_record]

/-- A finite string carries its length, as in a list of bits. -/
abbrev Word := Σ m : ℕ, Bits m

def write (c : Code W H) : Word := ⟨lengthOf W H c.size,pack c⟩

theorem pack_body (k : BitVec 5) (v : Bits m)
    (ok : m=lengthOf W H k) (hdr : header v=k) :
    write (body W H k v)=⟨m,v⟩ := by
  subst m
  rw [header_eq] at hdr
  rw [body_eq]
  unfold write pack
  dsimp only
  have eq : field k = front (r:=5) v :=
    (congrArg field hdr.symm).trans (field_value _)
  simp only [eq,record_read,flatten_row,glue_parts]

theorem pack_unpack (v : Bits m) (ok : m=(unpack W H v).bits) :
    write (unpack W H v)=⟨m,v⟩ := by
  exact pack_body (header v) v (ok.trans (length_eq _).symm) rfl

def check (W H a b n : ℕ) (v : Bits m) : Bool :=
  let c := unpack W H v
  decide (m=c.bits) && verify W H a b n c

theorem check_iff (v : Bits m) :
    check W H a b n v=true ↔
    m=(unpack W H v).bits ∧ verify W H a b n (unpack W H v)=true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]

theorem check_pack (c : Code W H) :
    check W H a b n (pack c) = verify W H a b n c := by
  simp [check,unpack_pack,length_eq]

theorem exact_format (v : Bits m) :
    check W H a b n v=true ↔
    ∃ c : Code W H, write c=⟨m,v⟩ ∧ verify W H a b n c=true := by
  constructor
  · intro h
    obtain ⟨ok,yes⟩ := (check_iff v).mp h
    exact ⟨_,pack_unpack v ok,yes⟩
  · rintro ⟨c,e,hc⟩
    have e' := congrArg (fun w : Word => check W H a b n w.2) e
    change check W H a b n (pack c) = check W H a b n v at e'
    rwa [← e',check_pack]

theorem size_bound {v : Bits m} (ok : check W H a b n v=true) :
    5≤m ∧ m≤5+52*(digits W+digits H) := by
  obtain ⟨eq,yes⟩ := (check_iff _).mp ok
  exact ⟨eq.symm ▸ Nat.le_add_right _ _,eq.trans_le (length_bound yes)⟩

/-- Sound for all boards of positive tile sides. -/
theorem sound {v : Bits m} (ha : 0<a) (hb : 0<b) (ok : check W H a b n v=true) :
    RealPacks W H a b n :=
  Binary.sound ha hb ((check_iff _).mp ok).2

/-- The bit-string verifier accepts exactly those counts witnessed by
at most 26 separated grids, possibly of larger capacity. -/
theorem representable :
    Cert W H a b 26 (n*(a*b)) ↔ ∃ m, ∃ v : Bits m, check W H a b n v=true := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := Binary.encode h
    exact ⟨_,pack c,(check_pack c).trans hc⟩
  · rintro ⟨_,v,hv⟩
    exact Binary.cert ((check_iff v).mp hv).2

/-- Completeness and the bit bound for all original inputs whose
normalized dimensions match the central-residue family. -/
theorem decision (h : Case d Q) (ha : 0<a) (hb : 0<b)
    (matched : Matches W H a b d Q) :
    RealPacks W H a b n ↔
      ∃ m≤5+52*(digits W+digits H), ∃ v : Bits m, check W H a b n v=true := by
  constructor
  · intro p
    obtain ⟨m,v,ok⟩ := representable.mp ((certificate_iff h ha hb matched).mp p)
    exact ⟨m,(size_bound ok).2,v,ok⟩
  · rintro ⟨_,_,_,hv⟩
    exact sound ha hb hv

#print axioms read_record
#print axioms record_read
#print axioms length_eq
#print axioms unpack_pack
#print axioms pack_unpack
#print axioms exact_format
#print axioms size_bound
#print axioms sound
#print axioms representable
#print axioms decision
end PalletLoading.Central.Stream
