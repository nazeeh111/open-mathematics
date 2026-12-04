import Std

namespace LockedPentagon

abbrev Cell := List Nat
abbrev Point := Int × Int × Int

def point : Nat → Point
  | 0 => (-798,0,399) | 1 => (1026,342,171) | 2 => (798,0,399)
  | 3 => (798,-532,266) | 4 => (756,-756,126) | 5 => (0,0,0)
  | _ => (0,0,1197)

def sub (a b : Point) : Point := (a.1-b.1, a.2.1-b.2.1, a.2.2-b.2.2)
def det (a b c : Point) : Int :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1) - a.2.1*(b.1*c.2.2-b.2.2*c.1)
    + a.2.2*(b.1*c.2.1-b.2.1*c.1)
def volume : Cell → Nat
  | [i,j,k,l] => (det (sub (point j) (point i)) (sub (point k) (point i))
                        (sub (point l) (point i))).natAbs
  | _ => 0

def combos : Nat → List Nat → List Cell
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, a::l => ((combos n l).map (a :: ·)) ++ combos (n+1) l

/-- Sorted selections are enumerated exhaustively at their cardinality. -/
theorem combos_complete {s l : List Nat} (h : s.Sublist l) : s ∈ combos s.length l := by
  induction h with
  | slnil => decide
  | @cons s l c h ih =>
    cases s with
    | nil => simp [combos]
    | cons x xs => exact List.mem_append_right _ ih
  | cons₂ c h ih =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def allowed (t : Cell) := !([[1,3],[1,4],[2,4]] : List Cell).any (fun e => e.all t.contains)
def pool := (combos 4 (List.range 7)).filter (fun c => allowed c && volume c != 0)
def original : List Cell := [[0,1,5,6],[0,4,5,6],[1,2,5,6],[2,3,5,6],[3,4,5,6]]

/-- The bit index encodes the three sorted vertex labels in base seven.
Xor of the four bits is the unoriented boundary over F₂. -/
def facebit : Cell → Nat
  | [i,j,k] => 2^(i+7*j+49*k)
  | _ => 0
def boundary (c : Cell) := (combos 3 c).foldl (fun b f => b ^^^ facebit f) 0

abbrev Sig := Nat × Nat
def total : List Cell → Sig
  | [] => (0,0)
  | c::l => let (v,b) := total l; (volume c + v, boundary c ^^^ b)

def select : List Cell → Sig → List (List Cell)
  | [], target => if target == (0,0) then [[]] else []
  | c::cs, (v,b) =>
    (if volume c ≤ v then
      (select cs (v-volume c,b ^^^ boundary c)).map (c :: ·) else []) ++ select cs (v,b)

/-- Every sorted subset passing both tests appears in the answer. -/
theorem include_valid {s l : List Cell} (h : s.Sublist l) : s ∈ select l (total s) := by
  induction h with
  | slnil => decide
  | cons c _ ih => exact List.mem_append_right _ ih
  | cons₂ c h ih =>
    unfold total
    simp only [select, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left,
      Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨_, ?_, rfl⟩
    simpa only [← Nat.xor_assoc, Nat.xor_comm (boundary c) _, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using ih

def double : List Cell := [[0,1,2,5],[0,1,2,6],[0,2,3,5],[0,2,3,6],[0,3,4,5],[0,3,4,6]]
def mixed : List Cell := [[0,1,5,6],[0,3,4,5],[0,3,4,6],[0,3,5,6],[1,2,5,6],[2,3,5,6]]

theorem normalized_volume : (total original).1 = 2124378144 := by decide +kernel
theorem eligible_count : pool.length = 12 := by decide +kernel
theorem three_mesh_candidates : select pool (total original) = [double,mixed,original] := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 0 in
  decide +kernel

def insertAtAll {α} (a : α) : List α → List (List α)
  | [] => [[a]]
  | b::tail => (a::b::tail) :: (insertAtAll a tail).map (b :: ·)

def orders {α} : List α → List (List α)
  | [] => [[]]
  | a::tail => (orders tail).flatMap (insertAtAll a)

private theorem insert_mem {α} (a : α) (l r : List α) :
    l ++ a::r ∈ insertAtAll a (l++r) := by
  induction l with
  | nil => cases r <;> simp [insertAtAll]
  | cons b l ih =>
    simp only [List.cons_append, insertAtAll, List.mem_cons, List.mem_map]
    exact Or.inr ⟨_,ih,rfl⟩

private theorem complete {w l : List Cell} (h : w.Perm l) : w ∈ orders l := by
  induction l generalizing w with
  | nil => simpa [orders] using h
  | cons a l ih =>
    obtain ⟨ha, _⟩ := List.cons_perm_iff_perm_erase.mp h.symm
    obtain ⟨p,q,rfl⟩ := List.append_of_mem ha
    have r : (p++q).Perm l := (List.perm_middle.symm.trans h).cons_inv
    exact List.mem_flatMap.mpr ⟨_,ih r,insert_mem a p q⟩

def route (w : List Cell) : Bool :=
  [1,2,5].all (w.headD []).contains && [3,4,5].all (w.getLastD []).contains &&
  (w.zip (w.drop 1)).all (fun (t,s) => (t.filter s.contains).length == 3)

private theorem checked :
    ([double,mixed,original].flatMap orders).any route = false := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 0 in
  decide +kernel

theorem impossible {s w : List Cell} (h : s.Sublist pool) (balance : total s = total original)
    (uses : w.Perm s) : route w = false := by
  have m := include_valid h
  rw [balance, three_mesh_candidates] at m
  have neg := List.any_eq_false.mp checked w (List.mem_flatMap.mpr ⟨s,m,complete uses⟩)
  simpa using neg

#print axioms impossible
end LockedPentagon
