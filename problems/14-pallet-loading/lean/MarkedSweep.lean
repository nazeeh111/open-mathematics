import MarkedPositions

/-! Projected sweep. A state contains the reduced projection at the
current line and, only when required, the entire projection.
The decoder receives rank and history records, with no positions or
phases from intervening unmarked lines except what those records encode. -/

namespace PalletLoading.Marked
open List

/-- The encoder sees the source layout. -/
structure Line where
  lo : ℕ
  pieces : Pieces
  marked : Bool
  deriving Repr

def bottom : Line := ⟨0,[],false⟩

def vacancy (h w : ℕ) (p : Line) :=
  holes h w p.lo p.pieces

def ranks (h w : ℕ) (p q : Line) :=
  vacancyRanks h w p.lo p.pieces q.lo q.pieces

def left (p q : Line) : ℤ := (p.lo:ℤ) - q.lo

def right (h w : ℕ) (p q : Line) : ℤ :=
  (reach h w q.lo q.pieces : ℤ) - reach h w p.lo p.pieces

/-- One record per processed line. The mark and endpoint changes are
external data, as are the lengths of both rank lists. -/
structure Record where
  marked : Bool
  dl : ℤ
  dr : ℤ
  before : List ℕ
  after : List ℕ
  history : History
  deriving Repr

def dirty (u v : List ℕ) : Bool := decide (¬ (u = [] ∧ v = []))

def incoming : List Record → Bool
  | [] => false
  | r::_ => dirty r.before r.after

def needed (marked : Bool) (tail : List Record) := marked || incoming tail

structure Memory where
  small : Word
  full : Option Word
  deriving Repr

def remember (w : ℕ) (p : Line) (keep : Bool) : Memory :=
  let u := word p.pieces
  ⟨normal w u, if keep then some u else none⟩

def note (h w : ℕ) (p q : Line) (keep : Bool) : Record :=
  ⟨q.marked, left p q, right h w p q, ranks h w p p, ranks h w p q,
    if keep then (pack w (word q.pieces)).2 else []⟩

def encode (h w : ℕ) (p : Line) : List Line → List Record
  | [] => []
  | q::qs =>
    let rest := encode h w q qs
    note h w p q (needed q.marked rest)::rest

def expected (h w : ℕ) : List Line → List Memory
  | [] => []
  | q::qs => remember w q (needed q.marked (encode h w q qs)) :: expected h w qs

def readBase (s : Memory) (r : Record) : Option Word :=
  if dirty r.before r.after then s.full else some s.small

/-- Use a cached unreduced word exactly on a dirty transition.
An out-of-range rank or unrequested history causes a rejection. -/
def step (h w t : ℕ) (s : Memory) (r : Record) (keep : Bool) : Option Memory := do
  let u ← readBase s r
  if (∀ j ∈ r.before, j ≤ u.length) ∧ (∀ j ∈ r.after, j ≤ u.length) then
    let z := advance w (t%w) (Nat.gcdA h w) u r.dl r.dr r.before r.after
    if keep then
      let v ← restore w z r.history
      return ⟨z,some v⟩
    else if r.history = [] then
      return ⟨z,none⟩
    else none
  else none

def decode (h w t : ℕ) (s : Memory) : List Record → Option (List Memory)
  | [] => some []
  | r::rs => do
    let z ← step h w t s r (needed r.marked rs)
    let out ← decode h w (t+1) z rs
    return z::out

def start : Memory := ⟨[],some []⟩

/-- Every line has precisely the projected tile origins incident to it.
The origin list is in one common order for the whole sweep. -/
def Consistent (h w : ℕ) (tiles : Origins) (t : ℕ) : List Line → Prop
  | [] => True
  | q::qs =>
    Fits h w (tiles.filter (hit t w)) q.lo q.pieces ∧ Consistent h w tiles (t+1) qs

variable {h w t : ℕ} {tiles : Origins} {p q : Line} {qs : List Line} {cached : Bool}

private theorem provided (p : Line) (w : ℕ) (u v : Word)
    (ok : dirty u v = true → cached = true) :
    (if dirty u v then (remember w p cached).full else some (remember w p cached).small) =
     some (baseFor w u v (word p.pieces)) := by
  by_cases e : u = [] ∧ v = []
  · simp [e.1,e.2,dirty,remember,baseFor]
  · have ec := ok (by simp [dirty,e])
    simp [dirty,remember,baseFor,e,ec]

private theorem good_ranks (h w : ℕ) (p q : Line) :
    let u := ranks h w p p
    let v := ranks h w p q
    let b := baseFor w u v (word p.pieces)
    (∀ i ∈ u, i ≤ b.length) ∧ (∀ i ∈ v, i ≤ b.length) := by
  dsimp only [baseFor]
  by_cases e : ranks h w p p = [] ∧ ranks h w p q = []
  · simp [e.1,e.2]
  · simp only [if_neg e]
    exact ⟨ranks_ok _ _ _ _ _ _,ranks_ok _ _ _ _ _ _⟩

theorem one_step (ph : 0 < h) (pw : 0 < w) (cop : h.Coprime w)
    (old : Fits h w (tiles.filter (prior t w)) p.lo p.pieces)
    (new : Fits h w (tiles.filter (hit t w)) q.lo q.pieces)
    (ready : dirty (ranks h w p p) (ranks h w p q) = true → cached = true)
    (keep : Bool) :
    step h w t (remember w p cached) (note h w p q keep) keep =
      some (remember w q keep) := by
  have update : advance w (t%w) (Nat.gcdA h w)
      (baseFor w (ranks h w p p) (ranks h w p q) (word p.pieces))
      (left p q) (right h w p q) (ranks h w p p) (ranks h w p q) =
      normal w (word q.pieces) :=
    transition_of_coprime ph pw cop (old.valid pw) (shared_cut old new)
  simp only [step,note,readBase,provided p w _ _ ready,
    Option.bind_eq_bind,Option.some_bind]
  have good := good_ranks h w p q
  dsimp only at good
  rw [if_pos good,update]
  cases keep <;> simp [remember,recovery pw (new.valid pw)]

theorem decoding (ph : 0 < h) (pw : 0 < w) (cop : h.Coprime w)
    (old : Fits h w (tiles.filter (prior t w)) p.lo p.pieces)
    (ordered : Consistent h w tiles t qs)
    (ready : incoming (encode h w p qs) = true → cached = true) :
    decode h w t (remember w p cached) (encode h w p qs) =
      some (expected h w qs) := by
  induction qs generalizing t p cached with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨new,rest⟩ := ordered
    let flag := needed q.marked (encode h w q qs)
    have ready' : incoming (encode h w q qs) = true → flag = true := by
      intro h₀
      simp [flag,needed,h₀]
    have next := ih (p:=q) (t:=t+1) (by rw [prior_succ]; exact new) rest ready'
    have this := one_step ph pw cop (p:=p) (q:=q) old new
      (show dirty (ranks h w p p) (ranks h w p q) = true → cached = true from ready) flag
    rw [encode,decode,expected]
    change (do
      let z ← step h w t (remember w p cached) (note h w p q flag) flag
      let out ← decode h w (t+1) z (encode h w q qs)
      pure (z :: out)) = _
    rw [this]
    simp only [Option.bind_eq_bind,Option.some_bind,next]
    rfl

theorem sweep (ph : 0 < h) (pw : 0 < w) (cop : h.Coprime w)
    (ordered : Consistent h w tiles 0 qs) :
    decode h w 0 start (encode h w bottom qs) = some (expected h w qs) :=
  decoding (p:=bottom) ph pw cop (initial tiles h w) ordered (cached:=true) (fun _ => rfl)

theorem marked_full (w : ℕ) (r : List Record) (mark : q.marked = true) :
    (remember w q (needed q.marked r)).full = some (word q.pieces) := by
  simp [remember,needed,mark]

end PalletLoading.Marked
