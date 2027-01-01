import MarkedSweep

/-! Interleaving the two restored words using one bit per tile.
The locations of the vacant cells are known and skipped. -/
namespace PalletLoading.Marked
open List

/-- A line profile in increasing order along the line.
The argument of either occupied constructor is the phase. -/
inductive Entry where
  | A (j : ℕ)
  | B (j : ℕ)
  | hole
  deriving DecidableEq, Repr

abbrev Profile := List Entry

def Entry.first : Entry → Piece
  | A j => .tile j
  | B _ => .other
  | hole => .empty

def Entry.second : Entry → Piece
  | A _ => .other
  | B j => .tile j
  | hole => .empty

def Entry.bit : Entry → Option Bool
  | A _ => some false
  | B _ => some true
  | hole => none

def order (s : Profile) := s.filterMap Entry.bit

/-- Fuel counts the remaining vacancies and orientation bits together. -/
def readMix (a b : ℕ) : ℕ → ℕ → List ℕ → List Bool → Word → Word → Option Profile
  | 0, _, [], [], [], [] => some []
  | 0, _, _, _, _, _ => none
  | n+1, y, miss, bits, u, v =>
    if miss.head? = some y then
      (readMix a b n (y+1) miss.tail bits u v).map (Entry.hole :: ·)
    else match bits,u,v with
      | false::bs, j::s, z => (readMix a b n (y+a) miss bs s z).map (Entry.A j :: ·)
      | true::bs, z, j::s => (readMix a b n (y+b) miss bs z s).map (Entry.B j :: ·)
      | _,_,_ => none

def recoverMix (a b y : ℕ) (miss : List ℕ) (bits : List Bool) (u v : Word) : Option Profile :=
  readMix a b (miss.length+bits.length) y miss bits u v

variable {a b y : ℕ} {s : Profile}

theorem holes_agree (a b y : ℕ) (s : Profile) :
    holes b a y (s.map Entry.second) = holes a b y (s.map Entry.first) := by
  induction s generalizing y with
  | nil => rfl
  | cons x s ih =>
    unfold holes at *
    cases x <;> simp [locate,Entry.second,Entry.first,Piece.vacant,Piece.span,ih]

theorem coverage (a b y : ℕ) (s : Profile) :
    height a b (s.map Entry.first) =
      a*(word (s.map Entry.first)).length + b*(word (s.map Entry.second)).length +
        (holes a b y (s.map Entry.first)).length := by
  rw [height_count a b y]
  have eo : others (s.map Entry.first) = (word (s.map Entry.second)).length := by
    unfold others word
    induction s with
    | nil => rfl
    | cons z s ih =>
      cases z <;> simp [Entry.first,Entry.second,Piece.phase] at ih ⊢ <;> exact ih
  rw [eo]

theorem fuel_eq (a b y : ℕ) (s : Profile) :
    (holes a b y (s.map Entry.first)).length + (order s).length = s.length := by
  unfold order holes
  induction s generalizing y with
  | nil => rfl
  | cons x s ih =>
    specialize ih (y + x.first.span a b)
    cases x <;> simp only [map_cons,Entry.first,locate,Piece.vacant,map_nil,
      length_cons,filterMap_cons,Entry.bit,Option.toList] at ih ⊢ <;> omega

private theorem no_hit {l : ℕ} (pa : 0 < a) (pb : 0 < b) (hy : y < l) (s : Pieces) :
    (holes a b l s).head? ≠ some y := by
  intro eq
  have hm := mem_of_mem_head? (show y ∈ (holes a b l s).head? by simp [eq])
  have lower := (coords_bounds pa pb hm).1
  omega

theorem interleave (pa : 0 < a) (pb : 0 < b) (s : Profile) (y : ℕ) :
    recoverMix a b y (holes a b y (s.map Entry.first)) (order s)
      (word (s.map Entry.first)) (word (s.map Entry.second)) = some s := by
  unfold recoverMix
  rw [fuel_eq]
  induction s generalizing y with
  | nil => rfl
  | cons x s ih =>
    rw [length_cons]
    cases x with
    | hole =>
      change readMix a b (s.length+1) y (y::holes a b (y+1) (s.map Entry.first))
        (order s) (word (s.map Entry.first)) (word (s.map Entry.second)) = _
      rw [readMix.eq_def]
      simp only [head?_cons,if_true,tail_cons,ih]
      rfl
    | A j =>
      change readMix a b (s.length+1) y (holes a b (y+a) (s.map Entry.first))
        (false::order s) (j::word (s.map Entry.first)) (word (s.map Entry.second)) = _
      rw [readMix,if_neg (no_hit pa pb (by omega) _)]
      simp only [ih]
      rfl
    | B j =>
      change readMix a b (s.length+1) y (holes a b (y+b) (s.map Entry.first))
        (true::order s) (word (s.map Entry.first)) (j::word (s.map Entry.second)) = _
      rw [readMix,if_neg (no_hit pa pb (by omega) _)]
      simp only [ih]
      rfl

structure Row where
  lo : ℕ
  profile : Profile
  marked : Bool
  deriving Repr

def Row.primary (p : Row) : Line := ⟨p.lo,p.profile.map Entry.first,p.marked⟩
def Row.secondary (p : Row) : Line := ⟨p.lo,p.profile.map Entry.second,p.marked⟩

/-- `orderBits` is empty on unmarked lines. -/
structure Request where
  lo : ℕ
  vacant : List ℕ
  marked : Bool
  orderBits : List Bool
  deriving Repr

def header (a b : ℕ) (p : Row) : Request :=
  ⟨p.lo,vacancy a b p.primary,p.marked,if p.marked then order p.profile else []⟩

def combine (a b : ℕ) : List Request → List Memory → List Memory → Option (List Profile)
  | [],[],[] => some []
  | r::rs,f::fs,g::gs => do
    let rest ← combine a b rs fs gs
    if r.marked then
      let u ← f.full
      let v ← g.full
      let m ← recoverMix a b r.lo r.vacant r.orderBits u v
      return m :: rest
    else return rest
  | _,_,_ => none

theorem combine_eq (pa : 0 < a) (pb : 0 < b) (ps : List Row) :
    combine a b (ps.map (header a b)) (expected a b (ps.map Row.primary))
      (expected b a (ps.map Row.secondary)) =
    some ((ps.filter Row.marked).map Row.profile) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [map_cons,map_cons,map_cons,expected,expected,combine,ih,filter_cons]
    cases mark : p.marked with
    | false => simp [header,mark]
    | true =>
      simp only [header,mark,Option.bind_eq_bind,Option.some_bind,if_true,map_cons,
        marked_full b _ (show p.primary.marked = true from mark),
        marked_full a _ (show p.secondary.marked = true from mark)]
      rw [show recoverMix a b p.lo (vacancy a b p.primary) (order p.profile)
        (word p.primary.pieces) (word p.secondary.pieces) = some p.profile from
          interleave pa pb _ _]
      rfl

/-- A projected record stream and a bit per marked tile recover all
marked profiles. The decoder sees the requests and records alone. -/
def readRows (a b : ℕ) (requests : List Request) (first second : List Record) :
    Option (List Profile) := do
  let fs ← decode a b 0 start first
  let gs ← decode b a 0 start second
  combine a b requests fs gs

def Uniform (a b : ℕ) (xs ys : Origins) (ps : List Row) : Prop :=
  Consistent a b xs 0 (ps.map Row.primary) ∧
  Consistent b a ys 0 (ps.map Row.secondary)

theorem readRows_correct (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    {xs ys : Origins} {ps : List Row} (occupancy : Uniform a b xs ys ps) :
    readRows a b (ps.map (header a b))
      (encode a b bottom (ps.map Row.primary))
      (encode b a bottom (ps.map Row.secondary)) =
      some ((ps.filter Row.marked).map Row.profile) := by
  simp only [readRows,sweep pa pb cop occupancy.1,sweep pb pa cop.symm occupancy.2,
    Option.bind_eq_bind,Option.some_bind]
  exact combine_eq pa pb ps

end PalletLoading.Marked
