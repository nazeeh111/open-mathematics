import Lean
import Std.Sat.CNF

/-! A selected undirected edge set is a spanning path with ends s and t
when its degree there is one, its degree elsewhere is two, and it meets
every nontrivial cut. Edge indices refer to the given finite edge list. -/
namespace SeedTerminal
open Std.Sat

structure Graph where
  size : Nat
  edges : List (Nat × Nat)
  deriving DecidableEq

open Lean in
elab "readSeedTerminalTriangles%" : term => do
  let text ← IO.FS.readFile "../factors/traceable-boundary-example.json"
  let json ← IO.ofExcept (Json.parse text)
  let facets : List (List Nat) ← IO.ofExcept (json.getObjValAs? _ "facets")
  pure (toExpr facets)

def seedFacets : List (List Nat) := readSeedTerminalTriangles%

/-- The seed exports terminal, terminal, transit, transit in that order.
    Intersecting in exactly two vertices is adjacency of boundary triangles. -/
def siteGraph (site : Nat) : Graph :=
  let fs := match site with
    | 0 => seedFacets.take 41
    | 1 => (seedFacets.drop 41).take 41
    | 2 => (seedFacets.drop 82).take 23
    | _ => (seedFacets.drop 105).take 23
  ⟨fs.length, fs.zipIdx.flatMap fun (a,i) =>
    fs.zipIdx.filterMap fun (b,j) =>
      if i < j && (a.filter b.contains).length == 2 then some (i,j) else none⟩

def incident (g : Graph) (v : Nat) : List Nat :=
  ((g.edges.zipIdx).filter (fun ((a,b),_) => a == v || b == v)).map Prod.snd

def crossing (g : Graph) (side : Nat) : List Nat :=
  ((g.edges.zipIdx).filter (fun ((a,b),_) => side.testBit a != side.testBit b)).map Prod.snd

structure SpanningPath (g : Graph) (s t : Nat) (x : Nat → Bool) : Prop where
  distinct : s ≠ t
  degrees : ∀ v < g.size, ((incident g v).filter x).length = if v == s || v == t then 1 else 2
  connected : ∀ side : Nat, 0 < side → side < 2^g.size - 1 → ((crossing g side).any x) = true

def positive (xs : List Nat) : CNF.Clause Nat := xs.map (·,true)
def negative (xs : List Nat) : CNF.Clause Nat := xs.map (·,false)

def rules (isEnd : Bool) : List Nat → CNF Nat
  | [a,b] => if isEnd then [positive [a,b],negative [a,b]] else [positive [a],positive [b]]
  | [a,b,c] => if isEnd then [positive [a,b,c],negative [a,b],negative [a,c],negative [b,c]]
               else [positive [a,b],positive [a,c],positive [b,c],negative [a,b,c]]
  | _ => []

theorem rules_sound (isEnd : Bool) (inc : List Nat) (x : Nat → Bool)
    (h : (inc.filter x).length = if isEnd then 1 else 2) :
    (rules isEnd inc).eval x = true := by
  match inc with
  | [] | [_] | _::_::_::_::_::_ => rfl
  | [a,b] =>
    cases isEnd <;> cases ha : x a <;> cases hb : x b <;>
      simp [rules, positive, negative, ha, hb] at *
  | [a,b,c] =>
    cases isEnd <;> cases ha : x a <;> cases hb : x b <;> cases hc : x c <;>
      simp [rules, positive, negative, ha, hb, hc] at *
  | [_,_,_,_] => rfl

def formula (g : Graph) (s t : Nat) (sides : List Nat) : CNF Nat :=
  (List.range g.size).flatMap (fun v => rules (v == s || v == t) (incident g v)) ++
    sides.map (fun side => positive (crossing g side))

theorem reject (g : Graph) (s t : Nat) (sides : List Nat)
    (bounds : ∀ side ∈ sides, 0 < side ∧ side < 2^g.size - 1)
    (bad : (formula g s t sides).Unsat) (x : Nat → Bool) : ¬ SpanningPath g s t x := by
  intro h
  have sat : (formula g s t sides).eval x = true := by
    simp only [formula, CNF.eval_append, Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      intro clause hc
      obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp hc
      exact List.all_eq_true.mp (rules_sound _ _ x (h.degrees v (List.mem_range.mp hv))) clause hm
    · apply List.all_eq_true.mpr
      intro clause hc
      obtain ⟨side, hs, rfl⟩ := List.mem_map.mp hc
      simpa [positive, CNF.Clause.eval, List.any_map, Function.comp_def] using
        h.connected side (bounds side hs).1 (bounds side hs).2
  rw [bad x] at sat
  contradiction

abbrev C := CNF.Clause Nat
abbrev L := Nat × Bool
abbrev Step := C × List Nat
def neg (l : L) : L := (l.1,!l.2)
def holds (x : Nat → Bool) (ls : List L) := ∀ l ∈ ls, x l.1 = l.2
def residual (c known : List L) := c.filter (fun l => !(known.contains (neg l)))

def rup (db : List C) (known : List L) : List Nat → Bool
  | [] => false
  | i :: tail =>
    match db[i]? with
    | none => false
    | some c =>
      match residual c known with
      | [] => true
      | [l] => rup db (l :: known) tail
      | _ => false

theorem residual_true {x : Nat → Bool} {c known : List L}
    (hc : CNF.Clause.eval x c = true) (hk : holds x known) : CNF.Clause.eval x (residual c known) = true := by
  obtain ⟨l, hl, ht⟩ := List.any_eq_true.mp hc
  apply List.any_eq_true.mpr
  refine ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, ht⟩
  simp
  intro hn
  have hf := hk (neg l) hn
  rcases l with ⟨i, b⟩
  cases b <;> simp_all [neg]

theorem rup_false {x : Nat → Bool} (db : List C) (hs : CNF.eval x db = true)
    (known : List L) (hk : holds x known) (hints : List Nat) : rup db known hints = false := by
  induction hints generalizing known with
  | nil => rfl
  | cons i t ih =>
    simp only [rup]
    split
    · rfl
    · rename_i c hget
      have hv := residual_true (List.all_eq_true.mp hs c (List.mem_of_getElem? hget)) hk
      split
      · rename_i he
        simp [he] at hv
      · rename_i l he
        apply ih
        intro j hj
        rcases List.mem_cons.mp hj with hj | hj
        · subst j
          rcases l with ⟨n,b⟩
          simpa [he] using hv
        · exact hk j hj
      · rfl

def replay (db : List C) : List Step → Bool
  | [] => false
  | (c,hints) :: rest => rup db (c.map neg) hints &&
      (if c.isEmpty then true else replay (db ++ [c]) rest)

theorem replay_sound (db : List C) (steps : List Step) (proof : replay db steps = true) :
    CNF.Unsat db := by
  intro x
  cases h : CNF.eval x db with
  | false => rfl
  | true =>
    exfalso
    induction steps generalizing db with
    | nil => simp [replay] at proof
    | cons st rest ih =>
      obtain ⟨c,hints⟩ := st
      simp only [replay, Bool.and_eq_true] at proof
      have hc : CNF.Clause.eval x c = true := by
        cases he : CNF.Clause.eval x c with
        | true => rfl
        | false =>
          have hk : holds x (c.map neg) := by
            intro k hmem
            obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hmem
            have hn := List.any_eq_false.mp he l hl
            rcases l with ⟨i,b⟩
            cases b <;> simp_all [neg]
          have hh := rup_false db h (c.map neg) hk hints
          simp [hh] at proof
      cases c with
      | nil => simp at hc
      | cons l ls =>
        apply ih (db ++ [l :: ls]) (by simpa using proof.2)
        simp [h,hc]

end SeedTerminal
