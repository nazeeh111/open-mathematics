import Lean

namespace ContractionRepair

abbrev Profile := Fin 5 → Fin 3
abbrev Edge := Nat × Nat
abbrev Coloring := Nat → Nat
abbrev Arc := Nat × Nat -- other endpoint, edge ID

def vertices : List Nat := List.range 5

def baseEdges : List Edge :=
  vertices.flatMap fun u => (vertices.filter (u < ·)).map fun v => (u, v)

def baseColor (i : Nat) : Nat :=
  ([0, 1, 2, 3, 2, 3, 4, 4, 0, 1] : List Nat).getD i 5

/-- Removing v from the ordered neighbor list makes u's zero-based index
either u or u - 1. Pair index zero with index 1 + the selected code. -/
def splitVertex (s : Profile) (v : Fin 5) (u : Nat) : Nat :=
  let rank := if u < v.val then u else u - 1
  2 * v.val + if rank == 0 || rank == (s v).val + 1 then 0 else 1

/-- IDs 0 through 9 are complementary edges. ID 10 + v is the matching
edge between the two halves of contracted vertex v. -/
def splitEdges (s : Profile) : List Edge :=
  (baseEdges.map fun (u, v) =>
    (splitVertex s (Fin.ofNat' 5 u) v, splitVertex s (Fin.ofNat' 5 v) u)) ++
  (vertices.map fun v => (2 * v, 2 * v + 1))

def incident (edges : List Edge) (v : Nat) : List Arc :=
  edges.zipIdx.filterMap fun ((a, b), i) =>
    if a == v then some (b, i) else if b == v then some (a, i) else none

def properAt (color : Coloring) (arcs : List Arc) : Bool :=
  arcs.all fun (_, i) =>
    arcs.all fun (_, j) => i == j || color i != color j

/-- A proper coloring is star if no oriented four-edge walk with the
vertex pattern of a path or a square has equal opposite colors. -/
def star (edges : List Edge) (color : Coloring) : Bool :=
  let ns := (List.range 10).map (incident edges)
  let arcs := fun v => ns.getD v []
  (List.range 10).all fun a =>
    properAt color (arcs a) &&
    (arcs a).all fun (b, i) =>
      (arcs b).all fun (c, j) =>
        (arcs c).all fun (d, k) =>
          if a != b && a != c && a != d && b != c && b != d && c != d &&
              color i == color k then
            (arcs d).all fun (e, l) =>
              e == b || e == c || e == d || color j != color l
          else true

/-- An oriented incidence records the endpoint reached and the edge ID. -/
def ArcAt (edges : List Edge) (a b i : Nat) : Prop :=
  (b, i) ∈ incident edges a

/-- The star condition stated directly on incident edges, simple paths, and squares. -/
def IsStar (edges : List Edge) (color : Coloring) : Prop :=
  (∀ a b c i j, a < 10 → ArcAt edges a b i → ArcAt edges a c j →
    i ≠ j → color i ≠ color j) ∧
  (∀ a b c d e i j k l, a < 10 → b < 10 → c < 10 → d < 10 →
    ArcAt edges a b i → ArcAt edges b c j → ArcAt edges c d k → ArcAt edges d e l →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    e ≠ b → e ≠ c → e ≠ d → color i = color k → color j ≠ color l)

private theorem cached_incident (edges : List Edge) {a : Nat} (ha : a < 10) :
    ((List.range 10).map (incident edges)).getD a [] = incident edges a := by
  have ha' : a < ((List.range 10).map (incident edges)).length := by simpa using ha
  simp [List.getElem?_eq_getElem ha', List.getElem_map, List.getElem_range]

theorem star_sound {edges : List Edge} {color : Coloring}
    (h : star edges color = true) : IsStar edges color := by
  unfold star at h
  dsimp only at h
  have atVertex := List.all_eq_true.mp h
  constructor
  · intro a b c i j ha hi hj hij
    have hprop := (Bool.and_eq_true _ _).mp (atVertex a (List.mem_range.mpr ha))
    have hp := hprop.1
    rw [cached_incident edges ha] at hp
    unfold properAt at hp
    have hpair := List.all_eq_true.mp (List.all_eq_true.mp hp (b, i) hi) (c, j) hj
    simpa [hij] using hpair
  · intro a b c d e i j k l ha hb hc hd hi hj hk hl hab hac had hbc hbd hcd heb hec hed hik
    have hwalk := ((Bool.and_eq_true _ _).mp (atVertex a (List.mem_range.mpr ha))).2
    rw [cached_incident edges ha] at hwalk
    have h₂ := List.all_eq_true.mp hwalk (b, i) hi
    dsimp only at h₂
    rw [cached_incident edges hb] at h₂
    have h₃ := List.all_eq_true.mp h₂ (c, j) hj
    dsimp only at h₃
    rw [cached_incident edges hc] at h₃
    have h₄ := List.all_eq_true.mp h₃ (d, k) hk
    dsimp only at h₄
    rw [cached_incident edges hd] at h₄
    have hlast : ((incident edges d).all fun (w, m) =>
        w == b || w == c || w == d || color j != color m) = true := by
      simpa [hab, hac, had, hbc, hbd, hcd, hik] using h₄
    have hpair := List.all_eq_true.mp hlast (e, l) hl
    simpa [heb, hec, hed] using hpair

structure Repair where
  first : Nat
  second : Nat
  flipped : List Nat
  terminal : Nat
  oldLast : Nat

def applyRepair (r : Repair) (i : Nat) : Nat :=
  if i == 10 + r.terminal then r.oldLast
  else if r.flipped.contains i then
    if baseColor i == r.first then r.second else r.first
  else baseColor i

/-- Each candidate comes from one of the two orientations of a four-edge
Hamilton path whose colors lie in the chosen pair, starting at its endpoint. -/
def repairs : List Repair :=
  vertices.flatMap fun x =>
    vertices.flatMap fun y =>
      if x < y then
        let arcs := fun v =>
          (incident baseEdges v).filter fun (_, i) => baseColor i == x || baseColor i == y
        vertices.flatMap fun a =>
          match arcs a with
          | [(b, i)] =>
            (arcs b).flatMap fun (c, j) =>
              if c == a then [] else
              (arcs c).flatMap fun (d, _) =>
                if d == a || d == b then [] else
                (arcs d).flatMap fun (e, _) =>
                  if e == a || e == b || e == c then []
                  else [⟨x, y, [i], b, baseColor i⟩, ⟨x, y, [i, j], c, baseColor j⟩]
          | _ => []
      else []

def check (s : Profile) : Bool :=
  let edges := splitEdges s
  star edges baseColor || repairs.any (fun r => star edges (applyRepair r))

def profile (a b c d e : Fin 3) (v : Fin 5) : Fin 3 :=
  match v.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

private theorem checked_profiles :
    ∀ (a b c d e : Fin 3), check (profile a b c d e) = true := by native_decide

theorem check_every_profile (s : Profile) : check s = true := by
  have h : profile (s 0) (s 1) (s 2) (s 3) (s 4) = s := by
    funext v
    obtain ⟨n, hn⟩ := v
    rcases n with _ | _ | _ | _ | _ | n
    all_goals first | rfl | omega
  exact h ▸ checked_profiles (s 0) (s 1) (s 2) (s 3) (s 4)

/-- The original coloring passes, or a permitted prefix repair does. -/
theorem local_repair (s : Profile) :
    star (splitEdges s) baseColor = true ∨
    ∃ r ∈ repairs, star (splitEdges s) (applyRepair r) = true := by
  have h := check_every_profile s
  unfold check at h
  simpa only [Bool.or_eq_true, List.any_eq_true] using h

theorem local_star_repair (s : Profile) :
    IsStar (splitEdges s) baseColor ∨
    ∃ r ∈ repairs, IsStar (splitEdges s) (applyRepair r) := by
  rcases local_repair s with h | ⟨r, hr, h⟩
  · exact Or.inl (star_sound h)
  · exact Or.inr ⟨r, hr, star_sound h⟩

end ContractionRepair
