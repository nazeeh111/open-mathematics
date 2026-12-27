import Paired36

/-!
The 23-site disk in the interface theorem. The reduction reads a finite
list of cuts and a proof tree. No conclusion is read from the file.
We use the elementary verifier and soundness proof of Paired36.
-/
namespace InterfaceDisk
open Lean Paired36

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def triangles : List (List Nat) :=
  [[0,1,2],[0,3,1],[2,1,4],[0,2,5],[0,6,3],[1,3,7],
   [1,7,4],[2,4,8],[2,8,5],[0,5,6],[3,6,9],[3,9,7],
   [4,7,10],[8,4,10],[5,8,11],[6,5,11],[6,11,9],[7,9,10],
   [8,10,12],[8,13,11],[9,11,13],[9,12,10],[8,12,14],[8,15,13],
   [9,13,16],[9,14,12],[8,14,17],[8,18,15],[13,15,16],[9,16,19],
   [9,20,14],[17,14,20],[8,17,18],[15,18,21],[16,15,21],[16,21,19],
   [9,19,20],[17,20,22],[18,17,22],[18,22,21],[22,19,21],[20,19,22]]

def doubles : List (List Nat) := [[11,17],[13,18],[21,25],[22,26],[30,36]]

def regions (pairs : List (List Nat)) : List (List Nat) :=
  pairs ++ ((List.range 42).filter fun i => !(pairs.flatten.contains i)).map (fun i => [i])

def panel (ids : List Nat) : List Nat :=
  (List.range 23).filter fun v => ids.any fun i => (triangles[i]?.getD []).contains v

def tiles : List (List Nat) := (regions doubles).map panel

def Mixed (f : Nat → Bool) : Prop :=
  ∀ t ∈ tiles, ∀ c : Bool, ∃ v ∈ t, f v = c

/-- A path in one color of the sphere graph, allowing length zero. -/
inductive Reaches (f : Nat → Bool) (c : Bool) (x : Nat) : Nat → Prop where
  | start : f x = c → Reaches f c x x
  | step {u v : Nat} : Reaches f c x u → f v = c →
      ∀ e ∈ triangles, u ∈ e → v ∈ e → Reaches f c x v

def ConnectedParts (f : Nat → Bool) : Prop :=
  ∀ x ∈ List.range 23, ∀ y ∈ List.range 23, f y = f x → Reaches f (f x) x y

abbrev Cut := List Nat × Nat × Bool × List Nat

private def input : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile "../interfaces/disk.json"))

elab "wallCuts%" : term => do
  let arr ← IO.ofExcept ((← input).getObjVal? "cuts" >>= Json.getArr?)
  let cuts : Array Cut ← arr.mapM fun j => do
    let a ← IO.ofExcept j.getArr?
    return (← IO.ofExcept (fromJson? a[0]!), ← IO.ofExcept a[1]!.getNat?,
      ← IO.ofExcept a[2]!.getBool?, ← IO.ofExcept (fromJson? a[3]!))
  return toExpr cuts.toList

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

elab "wallTree%" : term => do
  let j ← input
  IO.ofExcept (j.getObjVal? "proof" >>= encode)

def barriers : List Cut := wallCuts%
def derivation : ProofTree := wallTree%

def pole (c : Bool) : Nat := if c then 8 else 13

def valid (d : Cut) : Bool :=
  let (U,x,c,Y) := d
  decide (x < 23) && U.contains x && !(U.contains (pole c)) &&
  triangles.all fun t => !(t.any U.contains) || t.all fun j => U.contains j || Y.contains j

theorem valid_barriers : ∀ d ∈ barriers, valid d = true := by decide +kernel

def unitRow (s : List Nat) (c : Bool) : Clause := s.map fun v => (v,c)

def cutRow (d : Cut) : Clause :=
  let (_,x,c,Y) := d
  (x,!c) :: unitRow Y c

theorem cut_reason (f : Assignment) (hc : ConnectedParts f) (U : List Nat)
    (x : Nat) (c : Bool) (Y : List Nat) (hp : f (pole c) = c)
    (hv : valid (U,x,c,Y) = true) : SomeTrue f (cutRow (U,x,c,Y)) := by
  simp only [valid, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨hx,hu⟩,hpout⟩,hgraph⟩ := hv
  have hxin : x ∈ U := by simpa using hu
  have hpo : pole c ∉ U := by simpa using hpout
  by_cases he : f x = c
  · have hpr : pole c ∈ List.range 23 := by cases c <;> decide
    have hxv : x ∈ List.range 23 := List.mem_range.mpr (of_decide_eq_true hx)
    have hw := hc x hxv (pole c) hpr (hp.trans he.symm)
    rw [he] at hw
    apply Classical.byContradiction
    intro h
    have boundary : ∀ y ∈ Y, f y ≠ c := by
      intro y hy fy
      exact h ⟨(y,c), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, hy, rfl⟩), fy⟩
    have stays : ∀ z, Reaches f c x z → z ∈ U := by
      intro z hz
      induction hz with
      | start _ => exact hxin
      | @step u v _ fv t ht htu htv ih =>
        have hh := List.all_eq_true.mp hgraph t ht
        have someU : t.any U.contains = true :=
          List.any_eq_true.mpr ⟨u, htu, by simpa using ih⟩
        rw [someU] at hh
        have row : (t.all fun j => U.contains j || Y.contains j) = true := by simpa using hh
        have alt : v ∈ U ∨ v ∈ Y := by simpa using List.all_eq_true.mp row v htv
        exact alt.resolve_right (fun hv => boundary v hv fv)
    exact hpo (stays _ hw)
  · refine ⟨(x,!c), List.mem_cons_self, ?_⟩
    change f x = !c
    cases c <;> cases h : f x <;> simp [h] at he ⊢

def rules : List Clause :=
  [[(8,true)],[(11,false)],[(13,false)]] ++
  (tiles.flatMap fun t => [unitRow t true, unitRow t false]) ++ barriers.map cutRow

theorem obligations (f : Assignment) (hm : Mixed f) (hc : ConnectedParts f)
    (h8 : f 8 = true) (h11 : f 11 = false) (h13 : f 13 = false) :
    ∀ r ∈ rules, SomeTrue f r := by
  intro r hr
  rcases List.mem_append.mp hr with a | b
  · rcases List.mem_append.mp a with a | b
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at a
      rcases a with rfl | rfl | rfl
      · exact ⟨(8,true), by simp, h8⟩
      · exact ⟨(11,false), by simp, h11⟩
      · exact ⟨(13,false), by simp, h13⟩
    obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp b
    have get (c : Bool) : SomeTrue f (unitRow t c) := by
      obtain ⟨x,hx,he⟩ := hm t ht c
      exact ⟨(x,c), List.mem_map.mpr ⟨x,hx,rfl⟩, he⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact get true
    · exact get false
  obtain ⟨⟨U,x,c,Y⟩,hd,rfl⟩ := List.mem_map.mp b
  have pc : f (pole c) = c := by cases c <;> first | exact h8 | exact h13
  exact cut_reason f hc U x c Y pc (valid_barriers _ hd)

theorem certified : safe rules derivation [] = true := by decide +kernel

theorem no_turn (f : Nat → Bool) (hm : Mixed f) (hc : ConnectedParts f)
    (h8 : f 8 = true) (h11 : f 11 = false) (h13 : f 13 = false) : False :=
  sound f rules (obligations f hm hc h8 h11 h13) derivation [] (by simp [AllFalse]) certified

def flipped := (triangles.set 11 [9,10,3]).set 17 [7,3,10]

def checkTour (T jobs : List (List Nat)) (u : Nat) (o : List Nat) : Bool :=
  o.head? == some 19 && decide (3 ≤ o.length) && decide o.Nodup &&
  (o.all fun i => decide (i < 42)) &&
  ((regions jobs).all fun j => j.any o.contains) &&
  (ends o).all fun (a,b) =>
    let e := (T[a]?.getD []).filter (T[b]?.getD []).contains
    e.length == 2 && (!(a == 19 || b == 19) || e.contains u)

def atFlat : List Nat := [19,23,27,33,39,40,41,37,38,32,26,31,30,36,29,35,34,28,24,20,16,10,11,21,25,22,18,13,12,17,5,6,2,7,8,3,0,1,4,9,15,14]
def atThirteen : List Nat := [19,20,16,10,11,17,12,6,5,1,4,9,15,14,8,3,0,2,7,13,18,21,25,30,36,41,37,31,26,32,38,39,40,35,29,24,28,34,33,27,23]
def atEleven : List Nat := [19,14,15,16,10,11,5,6,2,0,1,4,9,3,8,7,13,12,17,21,25,22,26,32,27,23,28,34,33,39,38,37,31,30,36,41,40,35,29,24,20]
def atExtra : List Nat := [19,23,27,33,39,40,41,37,38,32,26,31,30,36,29,35,34,28,24,20,16,10,4,1,5,11,17,21,25,22,18,13,12,6,2,7,8,3,9,15,14]

theorem positive_orders :
    checkTour flipped doubles 8 atFlat = true ∧
    checkTour triangles doubles 13 atThirteen = true ∧
    checkTour triangles doubles 11 atEleven = true ∧
    checkTour triangles ([0,1] :: doubles) 8 atExtra = true := by decide +kernel

theorem labels :
    triangles[19]? = some [8,13,11] ∧ triangles.length = 42 ∧
    tiles.length = 37 ∧
    (([0,1] :: doubles).map fun t =>
      (List.range 23).filter fun v => t.all fun i => (triangles[i]?.getD []).contains v)
      = [[0,1],[7,9],[8,10],[9,12],[8,14],[9,20]] := by decide +kernel

#print axioms valid_barriers
#print axioms cut_reason
#print axioms obligations
#print axioms certified
#print axioms no_turn
#print axioms positive_orders
#print axioms labels
end InterfaceDisk
