import Lean

/-! A finite proof that a particular cubic graph has no connected
spanning two-factor. The checked constraints are degree two at every
node and meeting every nontrivial cut, with edges numbered from zero.

The JSON reader supplies *data*, including an untrusted refutation tree.
The proof uses kernel reduction and a soundness lemma for the checker.
Run in this directory to resolve the relative path. -/
namespace Fragment38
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
  IO.ofExcept (Json.parse (← IO.FS.readFile "../collars/fragment.json"))

private def getRows (key : String) : IO (List (List Nat)) := do
  IO.ofExcept ((← input).getObjValAs? _ key)

elab "fragmentFaces%" : term => do return toExpr (← getRows "faces")
elab "fragmentRows%" : term => do return toExpr (← getRows "rows")
elab "fragmentEdges%" : term => do
  let E : List (Nat × Nat) ← IO.ofExcept ((← input).getObjValAs? _ "edges")
  return toExpr E

elab "fragmentCuts%" : term => do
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

elab "fragmentTree%" : term => do
  let j ← input
  IO.ofExcept (j.getObjVal? "tree" >>= encode)

def faces : List (List Nat) := fragmentFaces%
def incidence : List (List Nat) := fragmentRows%
def edges : List (Nat × Nat) := fragmentEdges%
def cuts : List (List Nat × List Nat) := fragmentCuts%
def tree : ProofTree := fragmentTree%

def localRows : List Nat → List Clause
  | [a,b,c] => [[(a,true),(b,true)],[(a,true),(c,true)],[(b,true),(c,true)],
                 [(a,false),(b,false),(c,false)]]
  | _ => [[]]

def cutEdges (X : List Nat) := (List.range edges.length).filter fun i =>
  let e := edges[i]?.getD (0,0)
  X.contains e.1 != X.contains e.2

def proper (X : List Nat) : Bool :=
  (List.range 38).any X.contains && (List.range 38).any (fun i => !X.contains i)

def Adj (i j : Nat) : Bool :=
  (((faces[i]?.getD []).filter (faces[j]?.getD []).contains).length == 2)

def incident (i : Nat) : List Nat :=
  (List.range edges.length).filter (fun j =>
    let e := edges[j]?.getD (0,0)
    e.1 == i || e.2 == i)

theorem geometry_data :
    faces.length = 38 ∧ edges.length = 57 ∧
    edges = (List.range 38).flatMap (fun i =>
      ((List.range 38).filter (fun j => decide (i < j) && Adj i j)).map (Prod.mk i)) ∧
    incidence = (List.range 38).map incident ∧
    (∀ r ∈ incidence, r.length = 3) := by decide +kernel

theorem proper_cuts :
    ∀ c ∈ cuts, proper c.2 = true ∧ c.1 = cutEdges c.2 := by decide +kernel

def positive (L : List Nat) := L.map fun i => (i,true)

def constraints : List Clause :=
  incidence.flatMap localRows ++ cuts.map fun c => positive c.1

def Two (f : Assignment) : Prop :=
  ∀ r ∈ incidence, (r.filter f).length = 2

def Connected (f : Assignment) : Prop :=
  ∀ X, proper X = true → ∃ e ∈ cutEdges X, f e = true

theorem necessary (f : Assignment) (h : Two f) (k : Connected f) :
    ∀ c ∈ constraints, SomeTrue f c := by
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

theorem checked : safe constraints tree [] = true := by decide +kernel

theorem no_connected_two_factor (f : Assignment) (h : Two f) (k : Connected f) :
    False := sound f constraints (necessary f h k) tree [] (by simp [AllFalse]) checked

#print axioms sound
#print axioms geometry_data
#print axioms proper_cuts
#print axioms necessary
#print axioms checked
#print axioms no_connected_two_factor
end Fragment38
