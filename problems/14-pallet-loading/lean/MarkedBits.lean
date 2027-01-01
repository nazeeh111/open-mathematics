import MarkedSerialCost
import MarkedVacant

/-! A sweep encoded by actual bits. The only layout data read before
the sweep are the K pairs of vacant cell coordinates. Every marked
column can be selected externally. -/
namespace PalletLoading.Marked.Serial
open List Lines

variable {W H a b d n K : ℕ} {B : Fin n → Box}

def byColumn (f : ℕ → List ℕ) (ts : List ℕ) : History :=
  ts.flatMap (fun x => (f x).map (fun y => (x,y)))

def along (x : ℕ) (z : History) :=
  z.filterMap (fun p => if p.1 = x then some p.2 else none)

private theorem along_part (x j : ℕ) (u : List ℕ) :
    along x (u.map (fun y => (j,y))) = if j = x then u else [] := by
  unfold along
  induction u with
  | nil => simp
  | cons y u ih =>
    by_cases eq : j = x <;> simp [eq] at ih ⊢
    exact ih

private theorem along_cons (x i : ℕ) (ts : List ℕ) (f : ℕ → List ℕ) :
    along x (byColumn f (i::ts)) =
      (if i = x then f i else []) ++ along x (byColumn f ts) := by
  have app (u v : History) : along x (u++v) = along x u ++ along x v := by simp [along]
  change along x (((f i).map (fun y => (i,y))) ++ byColumn f ts) = _
  rw [app,along_part]

private theorem outside {x : ℕ} {ts : List ℕ} (f : ℕ → List ℕ) (miss : x ∉ ts) :
    along x (byColumn f ts) = [] := by
  induction ts with
  | nil => rfl
  | cons i ts ih =>
    obtain ⟨ne,none⟩ : x ≠ i ∧ x ∉ ts := by simpa using miss
    rw [along_cons,if_neg (Ne.symm ne),ih none,nil_append]

theorem along_eq {x : ℕ} {ts : List ℕ} (f : ℕ → List ℕ) (ok : ts.Nodup) (mem : x ∈ ts) :
    along x (byColumn f ts) = f x := by
  induction ts with
  | nil => contradiction
  | cons i ts ih =>
    obtain ⟨out,nd⟩ := nodup_cons.mp ok
    rw [along_cons]
    by_cases eq : i = x
    · subst i
      rw [if_pos rfl,outside f out,append_nil]
    · rw [if_neg eq,nil_append]
      exact ih nd ((mem_cons.mp mem).resolve_left (Ne.symm eq))

def vacanciesOf (B : Fin n → Box) (a b H : ℕ) (select : ℕ → Bool) (t : ℕ) :=
  vacancy a b (column B a b H select t).primary

def points (B : Fin n → Box) (a b W H : ℕ) (select : ℕ → Bool) : History :=
  byColumn (vacanciesOf B a b H select) (range W)

def sideInfo (H : ℕ) (select : ℕ → Bool) (list : History) (t : ℕ) : View :=
  ⟨0,H,along t list,select t⟩

theorem point_iff (pa : 0 < a) (pb : 0 < b) (g : Good B W H a b)
    (select : ℕ → Bool) (p : ℕ × ℕ) :
    p ∈ points B a b W H select ↔ p ∈ missing B W H := by
  rcases p with ⟨x,y⟩
  unfold points byColumn
  rw [mem_flatMap]
  constructor
  · rintro ⟨t,ht,hm⟩
    obtain ⟨z,hz,eq⟩ := mem_map.mp hm
    have xx : t = x := congrArg Prod.fst eq
    have yy : z = y := congrArg Prod.snd eq
    subst x y
    exact (vacant_column pa pb g select (mem_range.mp ht)).mp hz
  · intro hm
    have member := (Finset.mem_sdiff.mp hm).1
    have hx := axis_mem.mp (Finset.mem_product.mp member).1
    have lt : x < W := by simpa [board] using hx.2
    exact ⟨x,mem_range.mpr lt,mem_map.mpr ⟨y,(vacant_column pa pb g select lt).mpr hm,rfl⟩⟩

theorem short_points (pa : 0 < a) (pb : 0 < b) (g : Good B W H a b)
    (dw : W < 2^d) (dh : H < 2^d) (select : ℕ → Bool) :
    short d (points B a b W H select) := by
  intro p hp
  have hm := (point_iff pa pb g select p).mp hp
  have member := (Finset.mem_sdiff.mp hm).1
  have xy := Finset.mem_product.mp member
  have px := (axis_mem.mp xy.1).2
  have py := (axis_mem.mp xy.2).2
  simp only [board,zero_add] at px py
  exact ⟨px.trans dw,py.trans dh⟩

theorem point_count (pa : 0 < a) (pb : 0 < b) (g : Good B W H a b)
    (area : W*H = n*(a*b)+K) (select : ℕ → Bool) :
    (points B a b W H select).length = K := by
  have lemma1 (ts : List ℕ) :
      (byColumn (vacanciesOf B a b H select) ts).length =
      vacancies a b ((ts.map (column B a b H select)).map Row.primary) := by
    induction ts with
    | nil => rfl
    | cons i ts ih =>
      unfold byColumn at *
      rw [flatMap_cons,length_append,length_map,ih,map_cons,map_cons,vacancies]
      rfl
  exact (lemma1 (range W)).trans (blank_count pa pb g area select)

theorem read_views (pa : 0 < a) (pb : 0 < b) (g : Good B W H a b) (select : ℕ → Bool) :
    (range W).map (sideInfo H select (points B a b W H select)) =
    (columns B a b W H select).map (view a b) := by
  unfold columns
  rw [map_map]
  apply map_congr_left
  intro t ht
  have endAt : height a b (column B a b H select t).primary.pieces = H :=
    (at_window pa pb g (full_window pa pb g t (select t))).1
  have here : (column B a b H select t).lo = 0 := rfl
  simp only [Function.comp_apply,sideInfo,view,reach,endAt,here,zero_add,points,
    along_eq _ nodup_range ht]
  rfl

def payload (B : Fin n → Box) (a b W H d : ℕ) (select : ℕ → Bool) : Data :=
  putPairs d (points B a b W H select) ++
  stream a b d (H/(a*b)) sentinel (columns B a b W H select)

def readBoard (a b W H d K : ℕ) (select : ℕ → Bool) (bs : Data) :
    Option (List Profile × Data) := do
  let (coords,rest) ← getPairs d K bs
  read a b d (H/(a*b)) 0 startView beginSweep
    ((range W).map (sideInfo H select coords)) rest

theorem payload_correct (pa : 0 < a) (ab : a ≤ b) (cop : a.Coprime b)
    (dw : W < 2^d) (dh : H < 2^d) (db : b < 2^d) (g : Good B W H a b)
    (area : W*H = n*(a*b)+K) (select : ℕ → Bool) (tail : Data) :
    let rs := columns B a b W H select
    readBoard a b W H d K select (payload B a b W H d select ++ tail) =
      some ((rs.filter Row.marked).map Row.profile,tail) := by
  have pb := pa.trans_le ab
  have short := short_points pa pb g dw dh select
  have viewEq := read_views pa pb g select
  rw [← point_count pa pb g area select]
  simp only [readBoard,payload,append_assoc,getPairs_putPairs short,
    Option.bind_eq_bind,Option.some_bind,viewEq]
  exact recover_stream pa pb cop (ab.trans_lt db) db dh (column_uniform pa pb g select)
    (column_bound pa pb g select) tail

theorem marked_count (B : Fin n → Box) (a b W H : ℕ) (select : ℕ → Bool) :
    marks ((columns B a b W H select).map Row.primary) = ((range W).filter select).length := by
  unfold columns
  generalize range W = ts
  induction ts with
  | nil => rfl
  | cons x ts ih =>
    have mark : (column B a b H select x).primary.marked = select x := rfl
    rw [map_cons,map_cons,marks,mark,ih]
    cases e : select x <;> simp [e,cost,add_comm]

theorem payload_length (pa : 0 < a) (ab : a ≤ b)
    (dh : H < 2^d) (db : b < 2^d) (g : Good B W H a b)
    (area : W*H = n*(a*b)+K) (select : ℕ → Bool) :
    let m := ((range W).filter select).length
    (payload B a b W H d select).length ≤
      2*K*d + charge d (H/(a*b)) m K H a := by
  have pb := pa.trans_le ab
  have e := stream_bound pa ab db dh (column_uniform pa pb g select) (column_bound pa pb g select)
  dsimp only at e
  rw [blank_count pa pb g area,marked_count] at e
  rw [payload,length_append,putPairs_length,point_count pa pb g area]
  exact Nat.add_le_add_left e _

/-- The marked-column reader starts with one binary string. For every
choice of the marks it uses the listed field width and consumes precisely
its own payload. The caller supplies no vacancy coordinates, line profiles
or lengths of internal strings. -/
theorem real_data (pa : 0 < a) (ab : a ≤ b) (cop : a.Coprime b)
    (dw : W < 2^d) (dh : H < 2^d) (db : b < 2^d)
    (area : W*H = n*(a*b)+K) (packing : RealPacks W H a b n) :
    ∃ B : Fin n → Box, Good B W H a b ∧ ∀ select : ℕ → Bool,
    let m := ((range W).filter select).length
    let rs := columns B a b W H select
    ∃ code : Data, code.length ≤ 2*K*d + charge d (H/(a*b)) m K H a ∧
      ∀ tail, readBoard a b W H d K select (code ++ tail) =
        some ((rs.filter Row.marked).map Row.profile,tail) := by
  obtain ⟨B,g⟩ := integer_boxes packing
  exact ⟨B,g,fun select => ⟨payload B a b W H d select,
    payload_length pa ab dh db g area select,payload_correct pa ab cop dw dh db g area select⟩⟩

end PalletLoading.Marked.Serial
