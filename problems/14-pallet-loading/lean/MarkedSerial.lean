import MarkedFields

/-! A bit stream for one sweep. The decoder derives its restoration
schedule from the public line descriptions. On a marked line, the two
restored lengths give the number of orientation bits to consume. -/
namespace PalletLoading.Marked.Serial
open List

structure Registers where
  one : Memory
  two : Memory

def preload (a b : ℕ) (r : Row) (keep : Bool) : Registers :=
  ⟨remember b r.primary keep,remember a r.secondary keep⟩

def beginSweep : Registers := ⟨start,start⟩

def observe (r : Row) : List Profile := if r.marked then [r.profile] else []

def encoded (a b d q : ℕ) (p r : Row) (keep : Bool) : Data :=
  putRecords d (sendLog q keep) (note a b p.primary r.primary keep)
    (note b a p.secondary r.secondary keep) ++ (header a b r).orderBits

def stream (a b d q : ℕ) (p : Row) : List Row → Data
  | [] => []
  | r::rs =>
    let keep := cache (view a b r) (rs.map (view a b))
    encoded a b d q p r keep ++ stream a b d q r rs

def orientation (a b : ℕ) (r : View) (s : Registers) (bs : Data) :
    Option (List Profile × Data) := do
  if r.marked then
    let A ← s.one.full
    let B ← s.two.full
    let n := A.length+B.length
    let v ← recoverMix a b r.lo r.absent (bs.take n) A B
    pure ([v],bs.drop n)
  else pure ([],bs)

def readOne (a b d q t : ℕ) (p r : View) (keep : Bool)
    (s : Registers) (bs : Data) : Option (Registers × List Profile × Data) := do
  let (A,B,tape) ← pullRecords d (sendLog q keep) p r bs
  let f ← step a b t s.one A keep
  let g ← step b a t s.two B keep
  let (output,last) ← orientation a b r ⟨f,g⟩ tape
  pure (⟨f,g⟩,output,last)

def read (a b d q t : ℕ) (p : View) (s : Registers) :
    List View → Data → Option (List Profile × Data)
  | [], bs => some ([],bs)
  | r::rs, bs => do
    let (z,output,last) ← readOne a b d q t p r (cache r rs) s bs
    let (more,tail) ← read a b d q (t+1) r z rs last
    pure (output ++ more,tail)

variable {d q a b h w H t : ℕ} {p r : Row} {rs : List Row}
  {keep cached : Bool} {xs ys : Origins}

theorem orientations (pa : 0 < a) (pb : 0 < b) (r : Row)
    (expect : r.marked = true → keep = true) (tail : Data) :
    orientation a b (view a b r) (preload a b r keep)
      ((header a b r).orderBits ++ tail) = some (observe r,tail) := by
  cases mark : r.marked with
  | false => simp [orientation,observe,view,header,mark]
  | true =>
    have len : (word r.primary.pieces).length + (word r.secondary.pieces).length =
        (order r.profile).length := (order_length r.profile).symm
    simp only [orientation,view,preload,header,observe,remember,expect mark,mark,if_true,
      Option.bind_eq_bind,Option.some_bind,len,take_left,drop_left]
    rw [show recoverMix a b r.lo (vacancy a b r.primary) (order r.profile)
      (word r.primary.pieces) (word r.secondary.pieces) = some r.profile
        from interleave pa pb _ _]
    rfl

def Before (a b t : ℕ) (xs ys : Origins) (p : Row) :=
  Fits a b (xs.filter (prior t b)) p.lo p.primary.pieces ∧
  Fits b a (ys.filter (prior t a)) p.lo p.secondary.pieces

def AtIndex (a b t : ℕ) (xs ys : Origins) (r : Row) :=
  Fits a b (xs.filter (hit t b)) r.lo r.primary.pieces ∧
  Fits b a (ys.filter (hit t a)) r.lo r.secondary.pieces

def needOld (a b : ℕ) (p : Row) : List Row → Bool
  | [] => false
  | r::_ => dirty (view a b p).absent (view a b r).absent

theorem before_next (now : AtIndex a b t xs ys r) : Before a b (t+1) xs ys r := by
  unfold Before
  rw [prior_succ,prior_succ]
  exact now

theorem consume (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (da : a < 2^d) (db : b < 2^d) (dq : q < 2^d)
    (hp : Ready a b d q p) (hr : Ready a b d q r)
    (old : Before a b t xs ys p) (now : AtIndex a b t xs ys r)
    (available : dirty (view a b p).absent (view a b r).absent = true → cached = true)
    (expect : r.marked = true → keep = true) (tail : Data) :
    readOne a b d q t (view a b p) (view a b r) keep (preload a b p cached)
      (encoded a b d q p r keep ++ tail) =
      some (preload a b r keep,observe r,tail) := by
  have ca : dirty (ranks a b p.primary p.primary) (ranks a b p.primary r.primary) =
      dirty (view a b p).absent (view a b r).absent :=
    vacancy_dirty a b p.primary r.primary
  have cb : dirty (ranks b a p.secondary p.secondary) (ranks b a p.secondary r.secondary) =
      dirty (view a b p).absent (view a b r).absent := by
    rw [vacancy_dirty,pair_vacancy,pair_vacancy]
    rfl
  have ea := one_step (p:=p.primary) (q:=r.primary) (cached:=cached) pa pb cop old.1 now.1
    (fun eq => available (ca.symm.trans eq)) keep
  have eb := one_step (p:=p.secondary) (q:=r.secondary) (cached:=cached) pb pa cop.symm old.2 now.2
    (fun eq => available (cb.symm.trans eq)) keep
  have taken := parse_pair (first_note pb db dq hp hr keep)
    (second_note pa da dq hp hr keep) ((header a b r).orderBits ++ tail)
  rw [readOne,encoded,append_assoc,taken]
  have out := orientations pa pb r expect tail
  unfold preload at out
  simp only [Option.bind_eq_bind,Option.some_bind,preload,ea,eb,out]
  rfl

private theorem cache_keeps (a b : ℕ) (r : Row) (rs : List Row) :
    let k := cache (view a b r) (rs.map (view a b))
    (r.marked = true → k = true) ∧ (needOld a b r rs = true → k = true) := by
  dsimp only [cache,view]
  cases rs with
  | nil => simp [needOld]
  | cons x xs =>
    simp [needOld,view]
    exact ⟨Or.inl,Or.inr⟩

theorem stream_exact (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (da : a < 2^d) (db : b < 2^d) (dh : H < 2^d)
    (hp : Ready a b d (H/(a*b)) p) (old : Before a b t xs ys p)
    (okA : Consistent a b xs t (rs.map Row.primary))
    (okB : Consistent b a ys t (rs.map Row.secondary))
    (bound : boundedHeight a b H rs)
    (available : needOld a b p rs = true → cached = true) (tail : Data) :
    let q := H/(a*b)
    read a b d q t (view a b p) (preload a b p cached) (rs.map (view a b))
      (stream a b d q p rs ++ tail) =
      some ((rs.filter Row.marked).map Row.profile,tail) := by
  have dq := lt_of_le_of_lt (Nat.div_le_self H (a*b)) dh
  induction rs generalizing t p cached with
  | nil => rfl
  | cons r rs ih =>
    rw [map_cons,Consistent] at okA okB
    obtain ⟨fa,ta⟩ := okA
    obtain ⟨fb,tb⟩ := okB
    obtain ⟨one,more⟩ : height a b r.primary.pieces ≤ H ∧ boundedHeight a b H rs := by
      simpa [boundedHeight] using bound
    have hr := ready (r:=r) pa pb dh one (fa.valid pb) (fb.valid pa)
    have now : AtIndex a b t xs ys r := ⟨fa,fb⟩
    let flag := cache (view a b r) (rs.map (view a b))
    obtain ⟨front,back⟩ := cache_keeps a b r rs
    have advance := consume (cached:=cached) (keep:=flag) pa pb cop da db dq hp hr old now
      available front (stream a b d (H/(a*b)) r rs ++ tail)
    have next := ih hr (before_next now) ta tb more (cached:=flag) back
    dsimp only
    rw [map_cons,stream,append_assoc,read,advance]
    simp only [Option.bind_eq_bind,Option.some_bind,next]
    cases mark : r.marked <;> simp [mark,observe]

theorem recover_stream (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (da : a < 2^d) (db : b < 2^d) (dh : H < 2^d)
    (ok : Uniform a b xs ys rs) (bound : boundedHeight a b H rs) (tail : Data) :
    let q := H/(a*b)
    read a b d q 0 startView beginSweep (rs.map (view a b))
      (stream a b d q sentinel rs ++ tail) =
      some ((rs.filter Row.marked).map Row.profile,tail) :=
  stream_exact (cached:=true) pa pb cop da db dh (start_ready _ _ _ _)
    ⟨initial xs a b,initial ys b a⟩ ok.1 ok.2 bound (fun _ => rfl) tail

end PalletLoading.Marked.Serial
