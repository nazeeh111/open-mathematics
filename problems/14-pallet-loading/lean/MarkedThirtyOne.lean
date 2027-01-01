import MarkedFinish

/-! Physical replay of the seventeen by eleven example. The symbols
below specify the source of the records. The completion is listed
explicitly so the argument does not rely on the tiling algorithm. -/
namespace PalletLoading.Marked.ThirtyOne
open Lines

def low : Profile := [.B 0,.B 0,.B 0,.A 0]
def left : Profile := [.B 0,.A 1,.A 1,.A 1,.A 0]
def right : Profile := [.B 1,.A 2,.A 0,.A 0,.A 0]
def mid : Profile := [.A 2,.B 1,.A 0,.A 0,.A 0]
def short : Profile := [.A 0,.hole,.A 2]

/-- From the left wall through the last marked column, index 11. -/
def vertical : List Row :=
  [⟨0,low,false⟩,⟨0,low,false⟩,⟨0,low,false⟩,⟨0,low,false⟩,
   ⟨0,left,false⟩,⟨0,left,true⟩,⟨0,left,false⟩,
   ⟨0,[.B 0,.B 1,.B 1,.A 0],false⟩,⟨0,[.A 2,.hole,.B 1,.B 1,.A 0],false⟩,
   ⟨0,mid,false⟩,⟨0,mid,false⟩,⟨0,right,true⟩]

/-- Middle strip, rows 0 through 2, after removing all tiles
touching either marked column. The two coordinates are interchanged. -/
def horizontal : List Row :=
  [⟨6,[.A 0,.B 0],false⟩,⟨6,[.A 0,.B 0],false⟩,⟨6,short,true⟩]

def xwide : Origins :=
  [(8,0),(4,3),(11,3),(14,3),(4,5),(9,5),(12,5),(4,7),(9,7),(12,7),
   (0,9),(3,9),(6,9),(9,9),(12,9)]
def xtall : Origins :=
  [(0,0),(2,0),(4,0),(6,0),(11,0),(13,0),(15,0),(9,2),
   (0,3),(2,3),(7,3),(15,5),(0,6),(2,6),(7,6),(15,8)]

def recordsA (ps : List Row) := encode 2 3 bottom (ps.map Row.primary)
def recordsB (ps : List Row) := encode 3 2 bottom (ps.map Row.secondary)
def lines (ps : List Row) := ps.map (header 2 3)

set_option maxHeartbeats 2400000 in
theorem two_columns :
    readRows 2 3 (lines vertical) (recordsA vertical) (recordsB vertical) =
      some [left,right] := by
  have ok : Uniform 2 3 xwide xtall vertical := by
    simp only [Uniform,vertical,List.map_cons,List.map_nil,Consistent,Fits]
    repeat' apply And.intro
    all_goals decide
  exact readRows_correct (by decide) (by decide) (by decide) ok

theorem one_row :
    readRows 2 3 (lines horizontal) (recordsA horizontal) (recordsB horizontal) =
      some [short] := by
  have ok : Uniform 2 3 [(0,6),(3,7),(6,7),(2,9)] [(0,8),(9,6)] horizontal := by
    simp only [Uniform,horizontal,List.map_cons,List.map_nil,Consistent,Fits]
    decide
  exact readRows_correct (by decide) (by decide) (by decide) ok

/-- Five bits per integer, most significant first. -/
def five (x : ℕ) : List Bool :=
  [x.testBit 4,x.testBit 3,x.testBit 2,x.testBit 1,x.testBit 0]

def logBits (s : History) :=
  five s.length ++ s.flatMap (fun z => five z.1 ++ five z.2)

def fieldsOn (columns : Bool) : List Request → List Record → List Record → List Bool
  | r::rs,u::us,v::vs =>
    let ranks := u.before ++ u.after ++ v.before ++ v.after
    let hist := if columns && needed r.marked us then
        logBits u.history ++ logBits v.history else []
    ranks.flatMap five ++ hist ++ r.orderBits ++ fieldsOn columns rs us vs
  | _,_,_ => []

def data : List Bool :=
  five 8 ++ five 2 ++
  fieldsOn true (lines vertical) (recordsA vertical) (recordsB vertical) ++
  fieldsOn false (lines horizontal) (recordsA horizontal) (recordsB horizontal)

def number (s : List Bool) := s.foldl (fun k b => k*2 + b.toNat) 0

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
/-- Re-encode the generated records including the four final zero bits. -/
theorem stored_word :
    data.length = 132 ∧ number (data ++ [false,false,false,false]) =
      0x4082008200084200802008401080100800 := by
  decide

def pieces (t y : ℕ) (p : Profile) : List Box :=
  let z := recoverOrigins 2 3 t ⟨y,p,true⟩
  z.1.map (fun o => ⟨o.1,o.2,3,2⟩) ++ z.2.map (fun o => ⟨o.1,o.2,2,3⟩)

def reserved (p q r : Profile) : List Box :=
  pieces 5 0 p ++ pieces 11 0 q ++ (pieces 2 6 r).map Grids.turn

def extra : List Box :=
  [⟨0,0,2,3⟩,⟨0,3,2,3⟩,⟨0,6,2,3⟩,⟨0,9,3,2⟩,
   ⟨2,0,2,3⟩,⟨2,3,2,3⟩,⟨2,6,2,3⟩,⟨6,9,3,2⟩,
   ⟨7,3,2,3⟩,⟨7,6,2,3⟩,⟨8,0,3,2⟩,
   ⟨12,5,3,2⟩,⟨12,7,3,2⟩,⟨12,9,3,2⟩,⟨13,0,2,3⟩,
   ⟨14,3,3,2⟩,⟨15,0,2,3⟩,⟨15,5,2,3⟩,⟨15,8,2,3⟩]

def complete (first : List Profile) : Option (List Box) :=
  match first,readRows 2 3 (lines horizontal) (recordsA horizontal) (recordsB horizontal) with
  | [p,q],some [r] => some (reserved p q r ++ extra)
  | _,_ => none

theorem count : (reserved left right short).length = 12 ∧ extra.length = 19 := by decide

set_option maxHeartbeats 2400000 in
theorem checked : finish 17 11 2 3 31
    (lines vertical) (recordsA vertical) (recordsB vertical) complete = true := by
  unfold finish
  rw [two_columns]
  simp only [complete,one_row]
  decide

theorem optimum (n : ℕ) : RealPacks 17 11 2 3 n ↔ n ≤ 31 := by
  constructor
  · intro fit
    have := Regions.upper fit (by decide)
    omega
  · exact Samples.restrict (finish_sound checked)

#print axioms two_columns
#print axioms one_row
#print axioms stored_word
#print axioms count
#print axioms checked
#print axioms optimum
end PalletLoading.Marked.ThirtyOne
