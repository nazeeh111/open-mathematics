import MarkedBits
import MarkedThirtyOne

/-! Read the published seventeen-byte example, including its padding,
as a bit stream. The two support intervals in this instance are fixed
by the illustrated example. The nineteen completion tiles are explicit. -/
namespace PalletLoading.Marked.Serial.Demo
open PalletLoading.Marked.ThirtyOne

def stored := digits 136 0x4082008200084200802008401080100800
def pad : Data := [false,false,false,false]

def columnData := stream 2 3 5 1 sentinel vertical
def rowData := stream 2 3 5 0 sentinel horizontal
def coords : History := [(8,2)]

def marked (t : ℕ) := t == 5 || t == 11
def columnsFor (z : History) : List View := (List.range 12).map (sideInfo 11 marked z)

def stripeFor (z : History) : List View :=
  let rev := z.map Prod.swap
  (List.range 3).map fun t => ⟨6,11,along t rev,t == 2⟩

/-- This reads one vacancy, two column observations, and one row
observation. Each rank and each history is read from the argument. -/
def readExample (bs : Data) : Option (List Profile) := do
  let (z,tape) ← getPairs 5 1 bs
  let (u,s) ← read 2 3 5 1 0 startView beginSweep (columnsFor z) tape
  let (v,t) ← read 2 3 5 0 0 startView beginSweep (stripeFor z) s
  if t = pad then some (u ++ v) else none

def accepted (bs : Data) : Bool :=
  match readExample bs with
  | some [p,q,r] => checkOutput 17 11 2 3 31 (reserved p q r ++ ThirtyOne.extra)
  | _ => false

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem contents :
    stored = putPairs 5 coords ++ (columnData ++ (rowData ++ pad)) ∧
    10 + columnData.length + rowData.length = 132 := by
  decide

set_option maxHeartbeats 1600000 in
theorem read_columns (tail : Data) :
    read 2 3 5 1 0 startView beginSweep (columnsFor coords) (columnData ++ tail) =
      some ([ThirtyOne.left,ThirtyOne.right],tail) := by
  have ok : Uniform 2 3 xwide xtall vertical := by
    simp only [Uniform,vertical,List.map_cons,List.map_nil,Consistent,Fits]
    repeat' apply And.intro
    all_goals decide
  have size : boundedHeight 2 3 11 vertical := by
    simp only [boundedHeight,vertical,List.forall_mem_cons,List.forall_mem_nil]
    repeat' apply And.intro
    all_goals decide
  have eq : columnsFor coords = vertical.map (view 2 3) := by decide
  rw [eq]
  exact recover_stream (d:=5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok size tail

theorem read_stripe (tail : Data) :
    read 2 3 5 0 0 startView beginSweep (stripeFor coords) (rowData ++ tail) =
      some ([ThirtyOne.short],tail) := by
  have ok : Uniform 2 3 [(0,6),(3,7),(6,7),(2,9)] [(0,8),(9,6)] horizontal := by
    simp only [Uniform,horizontal,List.map_cons,List.map_nil,Consistent,Fits]
    decide
  have size : boundedHeight 2 3 5 horizontal := by
    simp only [boundedHeight,horizontal,List.forall_mem_cons,List.forall_mem_nil]
    decide
  have eq : stripeFor coords = horizontal.map (view 2 3) := by decide
  rw [eq]
  exact recover_stream (d:=5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok size tail

theorem read_example (tail : Data) :
    readExample (putPairs 5 coords ++ (columnData ++ (rowData ++ tail))) =
    if tail = pad then some [ThirtyOne.left,ThirtyOne.right,ThirtyOne.short] else none := by
  have ok : Serial.short 5 coords := by
    simp [Serial.short,coords]
  have head (s : Data) : getPairs 5 1 (putPairs 5 coords ++ s) = some (coords,s) :=
    getPairs_putPairs ok s
  simp only [readExample,head,Option.bind_eq_bind,Option.some_bind,read_columns,read_stripe]
  rfl

theorem read_stored : readExample stored = some [ThirtyOne.left,ThirtyOne.right,ThirtyOne.short] := by
  rw [contents.1,read_example,if_pos rfl]

set_option maxHeartbeats 2400000 in
theorem checked_word : accepted stored = true := by
  rw [accepted,read_stored]
  decide

theorem reject_bad_padding :
    readExample (putPairs 5 coords ++ (columnData ++ (rowData ++ [false,false,false,true]))) =
      none := by
  rw [read_example,if_neg (by decide)]

theorem sound {bs : Data} (ok : accepted bs = true) : RealPacks 17 11 2 3 31 := by
  unfold accepted at ok
  split at ok
  · exact output_sound ok
  · contradiction

theorem exact_count (n : ℕ) : RealPacks 17 11 2 3 n ↔ n ≤ 31 := by
  constructor
  · intro fit
    have := Regions.upper fit (by decide)
    omega
  · exact Samples.restrict (sound checked_word)

#print axioms parse_digits
#print axioms getPairs_putPairs
#print axioms parse_pair
#print axioms consume
#print axioms recover_stream
#print axioms stream_bound
#print axioms point_iff
#print axioms real_data
#print axioms contents
#print axioms read_stored
#print axioms checked_word
#print axioms reject_bad_padding
#print axioms sound
#print axioms exact_count
end PalletLoading.Marked.Serial.Demo
