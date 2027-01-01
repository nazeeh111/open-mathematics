import MarkedDigits
import MarkedVacant

/-! A line description visible to the decoder consists only of its support
endpoints, the vacancy positions in it and whether it is marked.
The coordinate changes and the four lengths of rank lists are public. -/
namespace PalletLoading.Marked.Serial
open List

structure View where
  lo : ℕ
  hi : ℕ
  absent : List ℕ
  marked : Bool
  deriving DecidableEq, Repr

def view (a b : ℕ) (r : Row) : View :=
  ⟨r.lo,reach a b r.lo r.primary.pieces,vacancy a b r.primary,r.marked⟩

def sentinel : Row := ⟨0,[],false⟩
def startView : View := ⟨0,0,[],false⟩

def cache (x : View) (later : List View) : Bool :=
  x.marked || match later with
    | [] => false
    | y::_ => dirty x.absent y.absent

def sendLog (q : ℕ) (keep : Bool) := keep && decide (q ≠ 0)

def putRecords (d : ℕ) (send : Bool) (u v : Record) :=
  putAll d u.before ++ putAll d u.after ++
  putAll d v.before ++ putAll d v.after ++
  putLog d send u.history ++ putLog d send v.history

def descriptor (p r : View) (old new : Word) (hs : History) : Record :=
  ⟨r.marked,(p.lo:ℤ)-r.lo,(r.hi:ℤ)-p.hi,old,new,hs⟩

def pullRecords (d : ℕ) (send : Bool) (p r : View) (bs : Data) :
    Option (Record × Record × Data) := do
  let (u,s₁) ← getAll d p.absent.length bs
  let (v,s₂) ← getAll d r.absent.length s₁
  let (x,s₃) ← getAll d p.absent.length s₂
  let (y,s₄) ← getAll d r.absent.length s₃
  let (h,s₅) ← getLog d send s₄
  let (k,t) ← getLog d send s₅
  return (descriptor p r u v h,descriptor p r x y k,t)

variable {d q a b h w H : ℕ} {p r : Row} {rs : List Row} {keep send : Bool}

theorem dual_height (a b : ℕ) (r : Row) :
    height b a r.secondary.pieces = height a b r.primary.pieces := by
  cases r with
  | mk l s mark =>
    change height b a (s.map Entry.second) = height a b (s.map Entry.first)
    induction s with
    | nil => rfl
    | cons z s ih => cases z <;> simp [Entry.first,Entry.second,Piece.span,ih]

theorem vacancy_dirty (h w : ℕ) (p r : Line) :
    dirty (ranks h w p p) (ranks h w p r) =
    dirty (vacancy h w p) (vacancy h w r) := by
  simp [dirty,ranks,vacancyRanks,vacancy]

theorem cache_first (a b : ℕ) (r : Row) (rs : List Row) :
    cache (view a b r) (rs.map (view a b)) =
    needed r.primary.marked (encode a b r.primary (rs.map Row.primary)) := by
  cases rs with
  | nil => rfl
  | cons q qs =>
    simp only [map_cons,cache,view,needed,encode,incoming,note,vacancy_dirty]
    rfl

theorem cache_second (a b : ℕ) (r : Row) (rs : List Row) :
    cache (view a b r) (rs.map (view a b)) =
    needed r.secondary.marked (encode b a r.secondary (rs.map Row.secondary)) := by
  rw [cache_first,needed,needed,same_trigger]
  rfl

structure Small (w d q : ℕ) (p : Line) : Prop where
  valid : Valid w (word p.pieces)
  fits : (word p.pieces).length < 2^d
  count : (pack w (word p.pieces)).2.length ≤ q

structure Ready (a b d q : ℕ) (p : Row) : Prop where
  first : Small b d q p.primary
  second : Small a d q p.secondary

theorem start_ready (a b d q : ℕ) : Ready a b d q sentinel := by
  have emp (w : ℕ) : Small w d q bottom :=
    ⟨by simp [Valid,word,bottom],Nat.pow_pos (by decide),Nat.zero_le _⟩
  exact ⟨emp b,emp a⟩

theorem ready (pa : 0 < a) (pb : 0 < b) (hd : H < 2^d)
    (bound : height a b r.primary.pieces ≤ H)
    (fa : Valid b (word r.primary.pieces)) (fb : Valid a (word r.secondary.pieces)) :
    Ready a b d (H/(a*b)) r := by
  have len : a*(word r.primary.pieces).length + b*(word r.secondary.pieces).length ≤ H := by
    have sum : height a b r.primary.pieces = a*(word r.primary.pieces).length +
        b*(word r.secondary.pieces).length + (vacancy a b r.primary).length :=
      coverage a b r.lo r.profile
    omega
  have x := Nat.le_mul_of_pos_left (word r.primary.pieces).length pa
  have y := Nat.le_mul_of_pos_left (word r.secondary.pieces).length pb
  have both := bounded pb pa fa fb len
  exact ⟨⟨fa,by omega,by omega⟩,⟨fb,by omega,by omega⟩⟩

structure Writable (d : ℕ) (send : Bool) (p r : View) (u : Record) : Prop where
  old : checkSize d u.before
  new : checkSize d u.after
  logFit : LogFits d send u.history
  old_length : u.before.length = p.absent.length
  new_length : u.after.length = r.absent.length
  reads : descriptor p r u.before u.after u.history = u

private theorem rank_size {p r : Line} (h : ℕ) (ok : Small w d q p) :
    checkSize d (ranks h w p r) := by
  intro i hi
  exact lt_of_le_of_lt (ranks_ok h w p.lo p.pieces r.lo r.pieces i hi) ok.fits

private theorem log_usable {p r : Line} (pw : 0 < w) (dw : w < 2^d) (dq : q < 2^d)
    (ok : Small w d q r) (h : ℕ) (keep : Bool) :
    LogFits d (sendLog q keep) (note h w p r keep).history := by
  cases keep with
  | false =>
    exact ⟨Nat.pow_pos (by decide),by simp [note,short],fun _ => rfl⟩
  | true =>
    have full := history_limits (recovery pw ok.valid)
    refine ⟨lt_of_le_of_lt ok.count dq,?_,?_⟩
    · intro z hz
      have data := full z hz
      exact ⟨lt_of_le_of_lt data.1 ok.fits,lt_trans data.2 dw⟩
    · intro zero
      have : q = 0 := by simpa [sendLog] using zero
      exact length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (this ▸ ok.count))

theorem first_note (pb : 0 < b) (db : b < 2^d) (dq : q < 2^d)
    (hp : Ready a b d q p) (hr : Ready a b d q r) (keep : Bool) :
    Writable d (sendLog q keep) (view a b p) (view a b r)
      (note a b p.primary r.primary keep) := by
  refine ⟨rank_size a hp.first,rank_size a hp.first,log_usable pb db dq hr.first a keep,?_,?_,rfl⟩
  all_goals simp [note,view,ranks,vacancyRanks,vacancy]

theorem second_note (pa : 0 < a) (da : a < 2^d) (dq : q < 2^d)
    (hp : Ready a b d q p) (hr : Ready a b d q r) (keep : Bool) :
    Writable d (sendLog q keep) (view a b p) (view a b r)
      (note b a p.secondary r.secondary keep) := by
  refine ⟨rank_size b hp.second,rank_size b hp.second,log_usable pa da dq hr.second b keep,?_,?_,?_⟩
  · simpa [view,note,ranks,vacancyRanks,vacancy] using congrArg length (pair_vacancy a b p)
  · simpa [view,note,ranks,vacancyRanks,vacancy] using congrArg length (pair_vacancy a b r)
  · simp only [note,view,descriptor,left,right,reach,dual_height]
    rfl

theorem parse_pair {x y : View} {u v : Record}
    (hu : Writable d send x y u) (hv : Writable d send x y v) (tail : Data) :
    pullRecords d send x y (putRecords d send u v ++ tail) = some (u,v,tail) := by
  have word (z : Record) (hz : Writable d send x y z) (s : Data) :
      getAll d x.absent.length (putAll d z.before ++ s) = some (z.before,s) ∧
      getAll d y.absent.length (putAll d z.after ++ s) = some (z.after,s) := by
    rw [← hz.old_length,← hz.new_length]
    exact ⟨getAll_putAll hz.old s,getAll_putAll hz.new s⟩
  have ub (s) := (word u hu s).1
  have ua (s) := (word u hu s).2
  have vb (s) := (word v hv s).1
  have va (s) := (word v hv s).2
  simp only [pullRecords,putRecords,append_assoc,ub,ua,vb,va,
    getLog_putLog hu.logFit,getLog_putLog hv.logFit,Option.bind_eq_bind,
    Option.some_bind,hu.reads,hv.reads]
  rfl

end PalletLoading.Marked.Serial
