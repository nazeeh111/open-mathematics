import Std

namespace FiveSpoke

abbrev Cell := List Nat
local instance : BEq Cell := instBEqOfDecidableEq
def canon (s : List Nat) : Cell := [0,1,2,3,4,5,6].filter s.contains
def port (i : Fin 5) : Cell := canon [6,i.val,(i.val+1)%5]
def owns (t f : Cell) : Bool := f.all t.contains
def adjacent (t s : Cell) : Bool := (t.filter s.contains).length == 3

/-- The pentagon fan consists of 012,023,034. The seven rows specify its
three possible central triangles, two central quadrilaterals, or no/full
central region. Outside it every triangle has one tetrahedron at each pole. -/
def decomposition (m : Fin 7) : List (List Nat) × List Nat :=
  match m.val with
  | 0 => ([[0,1,2],[0,2,3],[0,3,4]],[])
  | 1 => ([[0,2,3],[0,3,4]],[0,1,2])
  | 2 => ([[0,1,2],[0,3,4]],[0,2,3])
  | 3 => ([[0,1,2],[0,2,3]],[0,3,4])
  | 4 => ([[0,3,4]],[0,1,2,3])
  | 5 => ([[0,1,2]],[0,2,3,4])
  | _ => ([],[0,1,2,3,4])

def cells (m : Fin 7) : List Cell :=
  let (outer, polygon) := decomposition m
  let pairs := outer.flatMap fun t => [canon (6::t), canon (5::t)]
  pairs ++ (polygon.zip (polygon.drop 1 ++ polygon.take 1)).map
    fun (i,j) => canon [6,5,i,j]

/-- Search for an ordering of the unused cells. The first cell must satisfy
the supplied entrance predicate, and the last cell must own the exit port. -/
def search (exit : Cell) : Nat → (Cell → Bool) → List Cell → Bool
  | 0, _, _ => false
  | k+1, accept, pool =>
    pool.any fun c => accept c &&
      (if pool.length == 1 then owns c exit
       else search exit k (adjacent c) (pool.erase c))

def legal (exit : Cell) : (Cell → Bool) → List Cell → Prop
  | _, [] => False
  | accept, [c] => accept c = true ∧ owns c exit = true
  | accept, c::d::tail => accept c = true ∧ legal exit (adjacent c) (d::tail)

private theorem search_spec (exit : Cell) (n : Nat) (pool : List Cell)
    (len : pool.length = n) (accept : Cell → Bool) :
    search exit n accept pool = true ↔ ∃ w, w.Perm pool ∧ legal exit accept w := by
  induction n generalizing pool accept with
  | zero =>
    have e : pool = [] := List.length_eq_zero_iff.mp len
    subst pool
    simp [search, legal]
  | succ k ih =>
    simp only [search, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨c, hc, first, rest⟩
      have pp := List.perm_cons_erase hc
      have rem : (pool.erase c).length = k := by have := pp.length_eq; simp at this; omega
      by_cases single : pool.length = 1
      · have nil : pool.erase c = [] := List.length_eq_zero_iff.mp (by omega)
        exact ⟨[c], by rw [nil] at pp; exact pp.symm, first, by simpa [single] using rest⟩
      · simp [single] at rest
        obtain ⟨t, ht, hleg⟩ := (ih _ rem _).mp rest
        cases t with
        | nil => exact False.elim hleg
        | cons d tail => exact ⟨_, (ht.cons c).trans pp.symm, first, hleg⟩
    · rintro ⟨w, hw, hleg⟩
      cases w with
      | nil => exact False.elim hleg
      | cons c tail =>
        obtain ⟨hc, ht⟩ := List.cons_perm_iff_perm_erase.mp hw
        have rem : (pool.erase c).length = k := by
          have := hw.length_eq
          have := ht.length_eq
          simp at *
          omega
        cases tail with
        | nil =>
          have one : pool.length = 1 := by simpa using hw.length_eq.symm
          exact ⟨c,hc,hleg.1,by simpa [one] using hleg.2⟩
        | cons d tail =>
          have more : pool.length ≠ 1 := by have := hw.length_eq; simp at this; omega
          exact ⟨c,hc,hleg.1,by simpa [more] using ((ih _ rem _).mpr ⟨_,ht,hleg.2⟩)⟩

/-- Each omitted unordered port pair has been ruled out for this particular
labeled tetrahedral filling, not for other triangulations of the star. -/
def excluded (m : Fin 7) : List (Nat × Nat) :=
  match m.val with
  | 0 => [(0,1),(0,3),(0,4),(1,3),(1,4),(3,4)]
  | 1 => [(0,1),(2,3),(2,4),(3,4)]
  | 2 => [(0,1),(0,2),(1,2),(2,3),(2,4),(3,4)]
  | 3 => [(0,1),(0,2),(1,2),(3,4)]
  | 4 => [(0,1),(0,2),(1,2),(1,3),(1,4),(3,4)]
  | 5 => [(0,1),(0,3),(1,3),(2,3),(2,4),(3,4)]
  | _ => [(0,2),(0,3),(1,3),(1,4),(2,4)]

private theorem table : ∀ (m : Fin 7) (p q : Fin 5), p < q →
    search (port q) (cells m).length (fun c => owns c (port p)) (cells m) =
      !(excluded m).contains (p.val,q.val) := by
  set_option maxRecDepth 12000 in
  set_option maxHeartbeats 0 in
  decide +kernel

theorem strict_column_routes (m : Fin 7) (p q : Fin 5) (lt : p < q) :
    (∃ w, w.Perm (cells m) ∧ legal (port q) (fun c => owns c (port p)) w) ↔
    (excluded m).contains (p.val,q.val) = false := by
  rw [← search_spec _ _ _ rfl, table _ _ _ lt]
  simp

/-- The template lists have no duplicate cells or repeated vertex labels,
and each lateral port has a unique owner. -/
theorem incidence : ∀ (m : Fin 7) (p : Fin 5),
    (cells m).Nodup ∧ (∀ c ∈ cells m, c.Nodup ∧ c.length = 4) ∧
    ((cells m).filter (fun c => owns c (port p))).length = 1 := by
  decide +kernel

#print axioms incidence
#print axioms strict_column_routes

end FiveSpoke
