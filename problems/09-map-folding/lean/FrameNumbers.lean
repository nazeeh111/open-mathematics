import FrameSuite

/-!
Packed lookups for the finite placement proofs. The tables have no effect
on the statements. Each is checked against the list it replaces. A 10-bit
cell has two bits each for the slot and pass and six for a local address.
A 14-bit edge has two six-bit endpoints and a two-bit page.
-/
namespace ThreeRows.Frames
open Lift Transmission

set_option maxHeartbeats 150000000
set_option maxRecDepth 120000

def unpackCell (n i : Nat) : Cell :=
  let x := n >>> (10*i)
  ⟨x % 4, (x / 4) % 4, (x / 16) % 64⟩

def unpackEdge (n i : Nat) : Arrow :=
  let x := n >>> (14*i)
  ⟨x % 64, (x / 64) % 64, (x / 4096) % 4⟩

def edgeCode : Piece → Nat
  | .upright => 0xd436346cc4e14cd22e10bd12a283c942242c83e048ce1e1c0544d34c46144930b3014451492ca440c4500a24083503d20941083ce081c040
  | .reflected => 0xcd5218dd332305d22e10bca460cac942242cf22201c73a007144c34c06154d24b3110512442ca03114114a250c20f4020902053ce481d040
  | .x => 0x3a5b9b376a88c6b9d9992f6268a63957895f91696238d587578948653853931781292137d18347790824374f813f39c8039a685b6934c27a065a0b319a7586528b2694617092992557592482390595081d8a3555118722844d40519860524d1441f80491040d7de50450c21e743d0020575c4f39001
  | .y => 0x3a5b9b376a88c6b9d9992f6268a63957895f91696238d587578948653853854f812844b7d1910f790900b74f813f39c8039a685b6934c27a065a0b319a7586528b2694617092992557592482390595081d8e254551c622844d406158215349105207c45203117de50450c21d7840f020575c4f39001
  | .zx | .zy => 0x3bdf9f3f7ae8e7bb5d9d3772c8c73adb8b6fa9a9a2ba598967a1888639d7875f996865b955951791494138d3834f892824b85181474208041bee5f793ce2db875e0d39b2d5c7530d2cac71b0b31aab5b692ca29a86990a25a685865248289c5d8081d9a757591872694556051996454551442390513040d8e2524d0c2228445202058605141001

def nEdges (p : Piece) := 5 * width p - 3

theorem piece_data (p : Piece) :
    edges p = (List.range (nEdges p)).map (unpackEdge (edgeCode p)) := by
  cases p <;> decide +kernel

def fastTry (p : Piece) (e : Arrow) :=
  let c := min e.a e.b % width p
  let r := min e.a e.b / width p
  let offset := if e.page < 2 then 3*c+r else 3*(width p-1)+2*c+r
  offset < nEdges p ∧ unpackEdge (edgeCode p) offset = e

instance (p e) : Decidable (fastTry p e) := by unfold fastTry; infer_instance

theorem fastTry.sound {p e} (h : fastTry p e) : tryEdge p e := by
  unfold fastTry at h
  unfold tryEdge
  dsimp only at *
  have bound := h.1
  rw [piece_data]
  rw [List.getElem?_toArray, List.getElem?_eq_getElem (by simpa using bound)]
  simp only [List.getElem_map,List.getElem_range,h.2]

def localHinge (b : Frame) (x y : Cell) (p : Nat) : Prop :=
  (x.i = y.i ∧ x.s = y.s ∧ fastTry (b.part x.i x.s) ⟨x.a,y.a,p⟩) ∨
  (x.i = y.i ∧ x.s+1 = y.s ∧ p = lastPage (shape (b.part x.i x.s)) ∧
    ∃ r < 3, x.a = back (b.part x.i x.s) r ∧ y.a = front (b.part y.i y.s) r) ∨
  (p = 1 ∧ ∃ d : Bool, b.join = some d ∧
    ∃ r < 3, x = endPoint d (endLow d r) r ∧ y = endPoint d (endHigh d r) r)

instance (b x y p) : Decidable (localHinge b x y p) := by unfold localHinge; infer_instance

theorem localHinge.sound {b x y p} (h : localHinge b x y p) : b.has x y p := by
  rcases h with ⟨a,c,h⟩|h
  · exact .inl ⟨a,c,h.sound⟩
  · exact .inr h

def getCell (b : Frame) (count packed index : Nat) :=
  if index < count then unpackCell packed index else b.node index

theorem read_table {b : Frame} {m n : Nat}
    (h : b.cells = (List.range m).map (unpackCell n)) :
    b.node = getCell b m n := by
  funext x
  unfold getCell
  split
  · rename_i hx
    simp [Frame.node,h,getElem!_pos,hx]
  · rfl

def passed (b : Frame) (q : Test) (inputs outputs : List Row) (n : Nat) : Bool :=
  let x := getCell b q.size n
  let pair := fun p : Pair => (x p.1,x p.2)
  decide (b.cells = (List.range q.size).map (unpackCell n)) &&
  (List.range q.size).all (fun v => decide (b.member (x v) ∧ b.decode (x v) = v)) &&
  q.edges.toList.all (fun e => decide (e.a < q.size ∧ e.b < q.size ∧
    localHinge b (x e.a) (x e.b) (b.page e.page))) &&
  decide (q.given.toList.map pair = inputs.flatMap adjacent) &&
  decide (q.broken.toList.map (List.map pair) = outputs.map adjacent)

theorem of_table (b : Frame) (q : Test) (inputs outputs : List Row) (n : Nat)
    (good : passed b q inputs outputs n) :
    b.shows q inputs outputs := by
  simp only [passed, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range, Array.mem_toList] at good
  obtain ⟨⟨⟨⟨h,points⟩,hinges⟩,given⟩,broken⟩ := good
  simp only [← read_table h] at points hinges given broken
  refine ⟨⟨points,?_⟩,given,broken⟩
  intro e he
  obtain ⟨a,c,ok⟩ := hinges e he
  exact ⟨(points _ a).1,(points _ c).1,ok.sound⟩

end ThreeRows.Frames
