import Lean

/-! A kernel proof of the local forcing property from the paired-edge
construction. As in Fragment38.lean the JSON elaborator only supplies data.
Cycle edges are indexed by lexicographic order on node pairs. The last two
checks certify actual cyclic orders by triangle intersection. -/
namespace Paired36
open Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Literal := Nat × Bool
abbrev Assignment := Nat → Bool
abbrev Clause := List Literal

def Holds (f : Assignment) (u : Literal) := f u.1 = u.2
def SomeTrue (f : Assignment) (c : Clause) := ∃ u ∈ c, Holds f u
def AllFalse (f : Assignment) (L : Clause) := ∀ u ∈ L, ¬ Holds f u
def flip (u : Literal) : Literal := (u.1, !u.2)

inductive ProofTree where
  | conflict (i : Nat)
  | force (i : Nat) (lit : Literal) (rest : ProofTree)
  | branch (v : Nat) (yes no : ProofTree)
  deriving Inhabited

def readClause (F : List Clause) (i : Nat) := F[i]?.getD [(0,true),(0,false)]

def safe (F : List Clause) : ProofTree → Clause → Bool
  | .conflict i, L => (readClause F i).all (fun u => L.contains u)
  | .force i a t, L =>
      ((readClause F i).all (fun u => u == a || L.contains u)) &&
      safe F t (flip a :: L)
  | .branch x a b, L =>
      safe F a ((x,false)::L) && safe F b ((x,true)::L)

theorem false_cons (f : Assignment) (L : Clause) (u : Literal)
    (h : AllFalse f L) (hu : ¬ Holds f u) : AllFalse f (u :: L) := by
  intro b hb
  rcases List.mem_cons.mp hb with eq | hh
  · exact eq.symm ▸ hu
  exact h _ hh

theorem sound (f : Assignment) (F : List Clause)
    (hF : ∀ c ∈ F, SomeTrue f c) (t : ProofTree) (L : Clause)
    (hL : AllFalse f L) (ht : safe F t L = true) : False := by
  have get (i : Nat) : SomeTrue f (readClause F i) := by
    unfold readClause
    cases he : F[i]? with
    | none =>
      refine ⟨(0, f 0), ?_, rfl⟩
      cases ha : f 0 <;> simp
    | some row => exact hF row (List.mem_of_getElem? he)
  induction t generalizing L with
  | conflict i =>
    obtain ⟨u,hu,h⟩ := get i
    rw [safe] at ht
    exact hL u (by simpa using (List.all_eq_true.mp ht u hu)) h
  | force i a rest ih =>
    obtain ⟨u,hu,h⟩ := get i
    rw [safe,Bool.and_eq_true] at ht
    obtain ⟨hc,hr⟩ := ht
    have e : u = a ∨ u ∈ L := by simpa using List.all_eq_true.mp hc u hu
    rcases e with rfl | hmem
    · refine ih _ (false_cons _ _ _ hL ?_) hr
      unfold Holds at h ⊢
      simp [flip, h]
    exact hL u hmem h
  | branch x a b ia ib =>
    rw [safe,Bool.and_eq_true] at ht
    obtain ⟨ha,hb⟩ := ht
    cases e : f x with
    | false => exact ib _ (false_cons _ _ _ hL (by simp [Holds, e])) hb
    | true => exact ia _ (false_cons _ _ _ hL (by simp [Holds, e])) ha

private def input : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile "../pairs/forced.json"))

private def getRows (key : String) : IO (List (List Nat)) := do
  IO.ofExcept ((← input).getObjValAs? _ key)

elab "forcingFaces%" : term => do return toExpr (← getRows "faces")
elab "forcingRows%" : term => do return toExpr (← getRows "rows")
elab "forcingEdges%" : term => do
  let E : List (Nat × Nat) ← IO.ofExcept ((← input).getObjValAs? _ "edges")
  return toExpr E

elab "forcingCuts%" : term => do
  let C : List (List Nat × List Nat) ← IO.ofExcept ((← input).getObjValAs? _ "cuts")
  return toExpr C

private partial def encode (j : Json) : Except String Expr := do
  let data ← j.getArr?
  let i ← data[0]!.getNat?
  match data.size with
  | 1 => return mkApp (mkConst ``ProofTree.conflict) (toExpr i)
  | 3 =>
    let b ← data[1]!.getNat?
    let lit := (b/2, b%2 == 0)
    return mkApp3 (mkConst ``ProofTree.force) (toExpr i) (toExpr lit)
      (← encode data[2]!)
  | 4 =>
    return mkApp3 (mkConst ``ProofTree.branch) (toExpr i)
      (← encode data[1]!) (← encode data[2]!)
  | _ => throw "invalid rule"

elab "forcingTree%" : term => do
  let j ← input
  IO.ofExcept (j.getObjVal? "tree" >>= encode)

def faces : List (List Nat) := forcingFaces%
def incidence : List (List Nat) := forcingRows%
def edges : List (Nat × Nat) := forcingEdges%
def cuts : List (List Nat × List Nat) := forcingCuts%
def tree : ProofTree := forcingTree%

def localRows : List Nat → List Clause
  | [a,b,c] => [[(a,true),(b,true)],[(a,true),(c,true)],[(b,true),(c,true)],
                 [(a,false),(b,false),(c,false)]]
  | _ => [[]]

def cutEdges (X : List Nat) := (List.range edges.length).filter fun i =>
  let e := edges[i]?.getD (0,0)
  X.contains e.1 != X.contains e.2

def proper (X : List Nat) : Bool :=
  (List.range 36).any X.contains && (List.range 36).any (fun i => !X.contains i)

def Adj (i j : Nat) : Bool :=
  (((faces[i]?.getD []).filter (faces[j]?.getD []).contains).length == 2)

def incident (i : Nat) : List Nat :=
  (List.range edges.length).filter (fun j =>
    let e := edges[j]?.getD (0,0)
    e.1 == i || e.2 == i)

theorem geometry_data :
    faces.length = 36 ∧ edges.length = 54 ∧
    edges = (List.range 36).flatMap (fun i =>
      ((List.range 36).filter (fun j => decide (i < j) && Adj i j)).map (Prod.mk i)) ∧
    incidence = (List.range 36).map incident ∧
    (∀ r ∈ incidence, r.length = 3) := by decide +kernel

theorem proper_cuts :
    ∀ c ∈ cuts, proper c.2 = true ∧ c.1 = cutEdges c.2 := by decide +kernel

def positive (L : List Nat) := L.map fun i => (i,true)

def core : List Clause :=
  incidence.flatMap localRows ++ cuts.map fun c => positive c.1

def Two (f : Assignment) : Prop :=
  ∀ r ∈ incidence, (r.filter f).length = 2

def Connected (f : Assignment) : Prop :=
  ∀ X, proper X = true → ∃ e ∈ cutEdges X, f e = true

theorem necessary (f : Assignment) (h : Two f) (k : Connected f) :
    ∀ c ∈ core, SomeTrue f c := by
  intro c hc
  rcases List.mem_append.mp hc with a|b
  · obtain ⟨r,hr,e⟩ := List.mem_flatMap.mp a
    have rl := geometry_data.2.2.2.2 _ hr
    have hl := h r hr
    match r with
    | [i,j,k] =>
      cases x : f i <;> cases y : f j <;> cases z : f k <;>
        simp [x,y,z] at hl
      all_goals
        simp [localRows] at e
        rcases e with rfl|rfl|rfl|rfl <;> simp [SomeTrue,Holds,x,y,z]
    | [] => simp at rl
    | [_] => simp at rl
    | [_,_] => simp at rl
    | _::_::_::_::_ => simp at rl
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp b
  obtain ⟨hp,he⟩ := proper_cuts d hd
  obtain ⟨i,hi,t⟩ := k d.2 hp
  exact ⟨(i,true), List.mem_map.mpr ⟨i,he.symm ▸ hi,rfl⟩, t⟩

def pairs : List (List Nat) := [[3,9],[17,34],[25,46],[29,40]]

def Hits (f : Assignment) := ∀ p ∈ pairs, ∃ i ∈ p, f i = true

def constraints := (core ++ pairs.map positive) ++ [[(18,false)]]

theorem constraints_of_failure (f : Assignment) (h : Two f) (k : Connected f)
    (l : Hits f) (m : f 18 = false) : ∀ c ∈ constraints, SomeTrue f c := by
  intro c hc
  rcases List.mem_append.mp hc with h₁|h₂
  · rcases List.mem_append.mp h₁ with a|b
    · exact necessary f h k c a
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp b
    obtain ⟨i,hi,he⟩ := l p hp
    exact ⟨(i,true), List.mem_map.mpr ⟨i,hi,rfl⟩, he⟩
  simp only [List.mem_singleton] at h₂
  subst c
  exact ⟨(18,false), by simp, m⟩

theorem checked : safe constraints tree [] = true := by decide +kernel

theorem forced (f : Assignment) (h : Two f) (k : Connected f) (l : Hits f) :
    f 18 = true := by
  cases e : f 18 with
  | true => rfl
  | false =>
    exact False.elim (sound f constraints (constraints_of_failure f h k l e)
      tree [] (by simp [AllFalse]) checked)

elab "forcingOrd%" : term => do return toExpr (← getRows "orders")
elab "forcingExp%" : term => do return toExpr (← getRows "expanded")
elab "forcingExtra%" : term => do return toExpr (← getRows "more")

def orders : List (List Nat) := forcingOrd%
def expanded : List (List Nat) := forcingExp%
def extra : List (List Nat) := forcingExtra%

def ends (t : List Nat) := t.zip (t.drop 1 ++ t.take 1)

def isCycle (F : List (List Nat)) (t : List Nat) (skip : Nat) : Bool :=
  t.length == F.length && (List.range F.length).all t.contains &&
  (ends t).all (fun (i,j) =>
    ((F[i]?.getD []).filter (F[j]?.getD []).contains).length == 2 &&
    !(i == 10 && j == skip || j == 10 && i == skip))

def meets (t : List Nat) (p : List Nat) : Bool :=
  p.any fun i => (ends t).any (fun (a,b) =>
    edges[i]? == some (min a b, max a b))

def side (i : Nat) :=
  let (a,b) := edges[i]?.getD (0,0)
  match (faces[a]?.getD []).filter (faces[b]?.getD []).contains with
  | [x,y] => [min x y, max x y]
  | _ => []

theorem identification :
    side 18 = [1,10] ∧ edges[18]? = some (9,10) ∧
    pairs.map (List.map side) = [[[0,3],[0,6]],[[8,9],[3,9]],
    [[2,13],[13,18]],[[2,15],[15,16]]] := by decide +kernel

theorem witness_orders :
    orders.length = 2 ∧
    ((orders.zip [11,29]).all (fun (t,i) =>
       isCycle faces t i && pairs.all (meets t))) = true := by decide +kernel

theorem expanded_orders :
    extra.length = 3 ∧ expanded.length = 44 ∧
    ((extra.zip [9,11,29]).all (fun (t,i) =>
       isCycle expanded t i)) = true := by decide +kernel

#print axioms sound
#print axioms geometry_data
#print axioms proper_cuts
#print axioms necessary
#print axioms constraints_of_failure
#print axioms checked
#print axioms forced
#print axioms identification
#print axioms witness_orders
#print axioms expanded_orders
end Paired36
