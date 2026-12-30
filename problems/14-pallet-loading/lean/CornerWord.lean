import PeakFields
import GridCertificate

/-! The raw certificate of Section 3.3 of Four homogeneous grids in pallet loading.
The header occupies three bits. Each grid gives x, y, one turn bit,
a column count and a row count. Integer fields are most significant bit first.
The test uses bounds, pairwise separation and a sum of count products.
All correctness statements refer to the original, unscaled wall lengths. -/
namespace PalletLoading.CornerWord
open Lines Grids Finset Central.Stream

variable {W H a b n m k d : ℕ}

structure Entry where
  x : ℕ
  y : ℕ
  turn : Bool
  cols : ℕ
  rows : ℕ

def Entry.box (a b : ℕ) (g : Entry) : Box :=
  ⟨g.x, g.y, (if g.turn then b else a)*g.cols,
    (if g.turn then a else b)*g.rows⟩

theorem Entry.aligned (g : Entry) : Aligned a b (g.box a b) := by
  cases e : g.turn <;> simp [Aligned,Entry.box,e]

theorem Entry.area (g : Entry) :
    (g.box a b).w * (g.box a b).h = g.cols*g.rows*(a*b) := by
  cases e : g.turn <;> simp [Entry.box,e] <;> ring

theorem Entry.exists_of_box (p : Box) (ok : Aligned a b p) :
    ∃ g : Entry, g.box a b=p := by
  obtain ⟨x,y,w,h⟩ := p
  simp only [Aligned] at ok
  rcases ok with ⟨⟨u,hu⟩,⟨v,hv⟩⟩|⟨⟨u,hu⟩,⟨v,hv⟩⟩
  · subst w
    subst h
    exact ⟨⟨x,y,false,u,v⟩,rfl⟩
  · subst w
    subst h
    exact ⟨⟨x,y,true,u,v⟩,rfl⟩

def Valid (W H a b n : ℕ) (g : Fin k → Entry) : Prop :=
  1≤k ∧ k≤4 ∧ (∀ i, 0<(g i).cols ∧ 0<(g i).rows) ∧
  (∀ i, Within W H ((g i).box a b)) ∧
  (∀ i j, i≠j → Apart ((g i).box a b) ((g j).box a b)) ∧
  n≤∑ i, (g i).cols * (g i).rows

instance (W H a b n : ℕ) (g : Fin k → Entry) :
    Decidable (Valid W H a b n g) := by
  unfold Valid Within Apart
  infer_instance

theorem Valid.cert {g : Fin k → Entry} (h : Valid W H a b n g) :
    Cert W H a b 4 (n*(a*b)) := by
  obtain ⟨_,bound,_,inside,sep,total⟩ := h
  refine ⟨Fin k,inferInstance,fun i => (g i).box a b,by simpa using bound,
    fun _ => Entry.aligned _,inside,sep,?_⟩
  simp only [Entry.area,← sum_mul]
  exact Nat.mul_le_mul_right _ total

/-- Empty boxes can occur in the mathematical certificate. Remove them
before writing the binary word, retaining every unit of covered area. -/
theorem entries_of_cert (ha : 0<a) (hb : 0<b) (hn : 0<n)
    (h : Cert W H a b 4 (n*(a*b))) :
    ∃ (k : ℕ) (g : Fin k → Entry), Valid W H a b n g := by
  classical
  obtain ⟨I,t,p,card,dir,inside,sep,total⟩ := h
  let A (i : I) := (p i).w * (p i).h
  let P (i : I) := 0<A i
  let J := {i : I // P i}
  have keep : (∑ i : J, A i.val) = ∑ i : I, A i := by
    have eq := Fintype.sum_subtype_add_sum_subtype P A
    have zero : (∑ i : {i : I // ¬P i}, A i.val) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact Nat.eq_zero_of_not_pos i.property
    rw [zero, Nat.add_zero] at eq
    exact eq
  have pos : 0<∑ i : J, A i.val := by
    rw [keep]
    exact lt_of_lt_of_le (Nat.mul_pos hn (Nat.mul_pos ha hb)) total
  have nz : 0<Fintype.card J := by
    by_contra! hz
    haveI : IsEmpty J := Fintype.card_eq_zero_iff.mp (by omega)
    rw [Fintype.sum_empty] at pos
    exact Nat.lt_irrefl _ pos
  have small : Fintype.card J≤4 := (Fintype.card_subtype_le P).trans card
  let e := (Fintype.equivFin J).symm
  have build : ∀ i, ∃ g : Entry, g.box a b=p (e i).val :=
    fun i => Entry.exists_of_box _ (dir (e i).val)
  choose g hg using build
  have count (i : Fin (Fintype.card J)) :
      (g i).cols * (g i).rows * (a*b) = A (e i).val := by
    rw [← Entry.area,hg]
  refine ⟨Fintype.card J,g,nz,small,?_,?_,?_,?_⟩
  · intro i
    have ap : 0<A (e i).val := (e i).property
    rw [← count i] at ap
    have pp := Nat.pos_of_mul_pos_right ap
    exact ⟨Nat.pos_of_mul_pos_right pp,Nat.pos_of_mul_pos_left pp⟩
  · intro i
    rw [hg]
    exact inside _
  · intro i j ne
    rw [hg,hg]
    exact sep _ _ (fun h => ne (e.injective (Subtype.ext h)))
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos ha hb)
    rw [sum_mul,Fintype.sum_equiv e
      (fun i => (g i).cols * (g i).rows * (a*b)) (fun j => A j.val) count,keep]
    exact total

def width (W H : ℕ) := (max W H).log2+1
def stride (d : ℕ) := (d+d)+(1+(d+d))

theorem enough (W H : ℕ) : max W H < 2^width W H := by
  unfold width
  rcases Nat.eq_zero_or_pos (max W H) with zero|pos
  · rw [zero]
    exact Nat.pow_pos (by decide)
  exact (Nat.log2_lt pos.ne').mp (Nat.lt_succ_self _)

def put (d : ℕ) (g : Entry) : Bits (stride d) :=
  glue (glue (field (BitVec.ofNat d g.x)) (field (BitVec.ofNat d g.y)))
    (glue (fun _ : Fin 1 => g.turn)
      (glue (field (BitVec.ofNat d g.cols)) (field (BitVec.ofNat d g.rows))))

def get (d : ℕ) (v : Bits (stride d)) : Entry :=
  ⟨(value (front (front v))).toNat, (value (back (front v))).toNat,
    front (back v) 0, (value (front (back (back v)))).toNat,
    (value (back (back (back v)))).toNat⟩

theorem get_put (ha : 0<a) (hb : 0<b) {g : Entry}
    (h : Within W H (g.box a b)) :
    get (width W H) (put (width W H) g)=g := by
  have wm := (le_max_left W H).trans_lt (enough W H)
  have hm := (le_max_right W H).trans_lt (enough W H)
  have c := Nat.le_mul_of_pos_left g.cols
    (show 0 < if g.turn then b else a by split <;> assumption)
  have r := Nat.le_mul_of_pos_left g.rows
    (show 0 < if g.turn then a else b by split <;> assumption)
  simp only [Within,Entry.box] at h
  have hx : g.x < 2^width W H := by omega
  have hy : g.y < 2^width W H := by omega
  have hc : g.cols < 2^width W H := by omega
  have hr : g.rows < 2^width W H := by omega
  simp only [get,put,front_glue,back_glue,value_field,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hr]

def bit (v : Bits m) (i : ℕ) := if h : i<m then v ⟨i,h⟩ else false

def header (v : Bits m) : ℕ := (value (fun i : Fin 3 => bit v i.val)).toNat

def body (d k : ℕ) (v : Bits m) : Fin k → Entry :=
  fun i => get d (fun j => bit v (3+(j.val+stride d*i.val)))

def write (d : ℕ) (g : Fin k → Entry) : Bits (3+k*stride d) :=
  glue (field (BitVec.ofNat 3 k)) (flatten (fun i => put d (g i)))

theorem header_write (d : ℕ) (g : Fin k → Entry) (hk : k≤4) :
    header (write d g)=k := by
  have small : k<2^3 := by omega
  have eq (v : Bits (3+k*stride d)) :
      header v=(value (front (s:=k*stride d) v)).toNat := by
    unfold header
    congr 2
    funext i
    rw [bit,dif_pos (show i.val<3+k*stride d by omega)]
    rfl
  rw [eq,write,front_glue,value_field,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem body_write (ha : 0<a) (hb : 0<b) (g : Fin k → Entry)
    (h : ∀ i, Within W H ((g i).box a b)) :
    body (width W H) k (write (width W H) g)=g := by
  let D := width W H
  have eq (v : Bits (3+k*stride D)) (i : Fin k) :
      body D k v i = get D (row (back (r:=3) v) i) := by
    unfold body
    congr 1
    funext j
    have inside : 3+(j.val+stride D*i.val)<3+k*stride D :=
      (Fin.natAdd 3 (finProdFinEquiv (i,j))).isLt
    rw [bit,dif_pos inside]
    rfl
  change body D k (write D g)=g
  funext i
  rw [eq,write,back_glue,row_flatten]
  exact get_put ha hb (h i)

def check (W H a b n : ℕ) (v : Bits m) : Bool :=
  decide (m=3+header v*stride (width W H)) &&
    decide (Valid W H a b n (body (width W H) (header v) v))

theorem check_iff {v : Bits m} : check W H a b n v=true ↔
    m=3+header v*stride (width W H) ∧
      Valid W H a b n (body (width W H) (header v) v) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]

theorem check_write (ha : 0<a) (hb : 0<b) {g : Fin k → Entry}
    (h : Valid W H a b n g) :
    check W H a b n (write (width W H) g)=true := by
  rw [check_iff,header_write _ g h.2.1,body_write ha hb g h.2.2.2.1]
  exact ⟨rfl,h⟩

theorem length_bound {v : Bits m} (h : check W H a b n v=true) :
    3+(4*width W H+1)≤m ∧ m≤3+4*(4*width W H+1) := by
  obtain ⟨eq,lo,hi,_⟩ := check_iff.mp h
  rw [eq,show stride (width W H)=4*width W H+1 by unfold stride; omega]
  have left := Nat.mul_le_mul_right (4*width W H+1) lo
  rw [one_mul] at left
  exact ⟨Nat.add_le_add_left left _,Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _⟩

theorem sound (ha : 0<a) (hb : 0<b) {v : Bits m} (h : check W H a b n v=true) :
    RealPacks W H a b n :=
  (check_iff.mp h).2.cert.sound ha hb

theorem complete_iff (ha : 0<a) (hb : 0<b) (hn : 0<n) :
    (∃ (m : ℕ) (v : Bits m), check W H a b n v=true) ↔
      Cert W H a b 4 (n*(a*b)) := by
  constructor
  · rintro ⟨m,v,h⟩
    exact (check_iff.mp h).2.cert
  · intro h
    obtain ⟨k,g,ok⟩ := entries_of_cert ha hb hn h
    exact ⟨_,_,check_write ha hb ok⟩

#print axioms Entry.aligned
#print axioms Entry.area
#print axioms Entry.exists_of_box
#print axioms Valid.cert
#print axioms entries_of_cert
#print axioms enough
#print axioms get_put
#print axioms header_write
#print axioms body_write
#print axioms check_iff
#print axioms check_write
#print axioms length_bound
#print axioms sound
#print axioms complete_iff
end PalletLoading.CornerWord

