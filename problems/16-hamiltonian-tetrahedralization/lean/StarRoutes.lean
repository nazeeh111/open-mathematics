import Std

/-!
Finite routing obstructions for the two link polygons. A cell or face is
represented by the bits of its vertices, numbered from zero. In dimension
three a port and a cell meet in three labels precisely for incidence.
Two distinct cells meet in three labels precisely for face adjacency in
a mesh. The geometric derivation of the cell lists is separate.
-/
namespace StarRoutes
set_option maxHeartbeats 0
set_option maxRecDepth 65000

abbrev Cells := List Nat
abbrev Links := List (Nat × Nat)

def bit (i : Nat) := 2^i
def clearLow (n : Nat) := n &&& (n-1)
def touch (a b : Nat) : Bool :=
  let v := clearLow (clearLow (a &&& b))
  v != 0 && clearLow v == 0

/-- Read each path from its first specified face to its last. The first
component of the first pending pair is the arrival face, or the preceding
cell if that path has already started. All cells must be consumed. -/
inductive Routing : Cells → Links → Prop
  | nil : Routing [] []
  | close {L : Cells} {r : Links} {a b c : Nat} :
    c ∈ L → touch a c → touch b c → Routing (L.erase c) r →
    Routing L ((a,b)::r)
  | step {L : Cells} {r : Links} {a b c : Nat} :
    c ∈ L → touch a c → Routing (L.erase c) ((c,b)::r) →
    Routing L ((a,b)::r)

def check : Nat → Cells → Links → Bool
  | _, L, [] => L.isEmpty
  | 0, _, _::_ => false
  | f+1, L, (a,b)::r => L.any fun c =>
    touch a c && ((touch b c && check f (L.erase c) r) ||
      check f (L.erase c) ((c,b)::r))

theorem complete {L : Cells} {R : Links} (h : Routing L R) :
    check L.length L R = true := by
  induction h with
  | nil => rfl
  | @close L r a b c hc ha hb _ ih =>
    have hl : L.length = (L.erase c).length + 1 := by
      have hp := List.length_pos_of_mem hc
      rw [List.length_erase_of_mem hc]
      omega
    rw [hl, check]
    exact List.any_eq_true.mpr ⟨c,hc,by simp [ha,hb,ih]⟩
  | @step L r a b c hc ha _ ih =>
    have hl : L.length = (L.erase c).length + 1 := by
      have hp := List.length_pos_of_mem hc
      rw [List.length_erase_of_mem hc]
      omega
    rw [hl, check]
    exact List.any_eq_true.mpr ⟨c,hc,by simp [ha,ih]⟩

theorem sound {L : Cells} {R : Links} {f : Nat} (h : check f L R = true) :
    Routing L R := by
  induction f generalizing L R with
  | zero =>
    cases R with
    | nil => cases L with
      | nil => exact .nil
      | cons => contradiction
    | cons => contradiction
  | succ f ih =>
    cases R with
    | nil => cases L with
      | nil => exact .nil
      | cons => contradiction
    | cons p r =>
      obtain ⟨a,b⟩ := p
      rw [check] at h
      obtain ⟨c,hc,t⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, Bool.or_eq_true] at t
      rcases t with ⟨ha,⟨hb,h1⟩|h2⟩
      · exact .close hc ha hb (ih h1)
      · exact .step hc ha (ih h2)

def port (m i : Nat) := bit (m+1) + bit i + bit ((i+1)%m)
def contacts (m : Nat) (r : Links) : Links :=
  r.map fun (a,b) => (port m a, port m b)

/-- All triangulations of the consecutive polygon from i to j, with
one virtual apex bit added to every triangle. Split at the triangle on
the side joining the extreme labels. -/
def triangulations (pole : Nat) : Nat → Nat → Nat → List Cells
  | 0, _, _ => [[]]
  | fuel+1, i, j =>
    if j ≤ i+1 then [[]] else
    (List.range (j-i-1)).flatMap fun k =>
      let h := i+1+k
      (triangulations pole fuel i h).flatMap fun L =>
        (triangulations pole fuel h j).map fun R =>
          (bit pole + bit i + bit h + bit j) :: (L++R)

def hexagons := triangulations 7 4 0 5
def sixFillings : List Cells := [
  [99,163,86,150,92,156,114,178],
  [195,198,204,216,240,225],
  [99,163,198,204,216,240,226],
  [99,163,92,156,198,212,240,226],
  [92,156,195,198,212,240,225]]

def misses : List Links := [
  [(0,1),(2,3)], [(0,5),(1,3)], [(0,4),(2,3)],
  [(0,5),(1,2)], [(1,2),(3,4)], [(0,1),(4,5)]]

def sevenFillings : List Cells := [
  [142,270,139,267,169,297,184,312,225,353],
  [387,390,396,408,432,480,449],
  [184,312,387,390,396,424,480,449],
  [184,312,225,353,387,390,396,424,417],
  [169,297,184,312,225,353,387,390,396,393],
  [139,267,169,297,184,312,225,353,390,396,394],
  [225,353,387,390,396,408,432,417]]

theorem fourteen : hexagons.length = 14 := by decide +kernel
private theorem hits :
    (hexagons.all fun h => misses.any fun m =>
      check h.length h (contacts 6 m)) = true := by decide +kernel
private theorem excludes :
    (sixFillings.any fun l => misses.any fun m =>
      check l.length l (contacts 6 m)) = false := by decide +kernel
private theorem seven :
    (sevenFillings.any fun l => check l.length l (contacts 7 [(0,2)])) =
      false := by decide +kernel

theorem noHexagon {h : Cells} (hh : h ∈ hexagons) :
    ∃ m ∈ misses, Routing h (contacts 6 m) ∧
      ∀ l ∈ sixFillings, ¬ Routing l (contacts 6 m) := by
  obtain ⟨m,hm,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp hits h hh)
  refine ⟨m,hm,sound ok,?_⟩
  intro l hl route
  have hn := List.any_eq_false.mp excludes l hl
  exact hn (List.any_eq_true.mpr ⟨m,hm,complete route⟩)

theorem noSeven {l : Cells} (hl : l ∈ sevenFillings) :
    ¬ Routing l (contacts 7 [(0,2)]) := by
  intro h
  have hn := List.any_eq_false.mp seven l hl
  exact hn (complete h)

#print axioms complete
#print axioms sound
#print axioms fourteen
#print axioms noHexagon
#print axioms noSeven
end StarRoutes
