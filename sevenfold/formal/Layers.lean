import Residue

/-! A finite disk certificate via diagonals. Each level x-y+1 contains
    ordered maximal runs. Adjacent runs on different levels are linked
    exactly when they have at least one common side. Each nonroot run
    gives a path toward a unique root by decreasing rank.

    We check the connectivity witness, the edge count, and the exclusion
    of diagonal point contacts in both directions. The interpretation of
    these combinatorial tests as planar disk topology is a written lemma. -/
namespace Nets.Certificate

structure Segment where
  row : Run
  rank : Nat

abbrev Level := List Segment
abbrev Layout := List Level

def Segments (l : Layout) := l.flatten.map Segment.row

def Segment.low (r : Segment) := r.row.y
def Segment.high (r : Segment) := r.row.y + r.row.n

/-- Lower level cell at ordinate y has upper level neighbors at y and y-1. -/
def touches (lower upper : Segment) :=
  decide (lower.low ≤ upper.high ∧ upper.low < lower.high)

def site (l : Level) (y : Nat) :=
  l.any fun r => decide (r.low ≤ y ∧ y < r.high)

def separated : Level → Bool
  | [] => true
  | r::rs => rs.all (fun t => decide (r.high < t.low)) && separated rs

def shape (d : Nat) (l : Level) := separated l && l.all fun r =>
  decide (0 < r.row.n ∧ r.row.x + 1 = r.row.y + d)

def lowerRank (a b : Level) (r : Segment) :=
  r.rank == 0 ||
  a.any (fun u => decide (u.rank < r.rank) && touches u r) ||
  b.any (fun u => decide (u.rank < r.rank) && touches r u)

/-- For every consecutive pair on this diagonal at y and y+1, at
    least one of the two intervening side neighbors exists. -/
def alongOK (a b : Level) (r : Segment) :=
  (List.range (r.row.n-1)).all fun i =>
    site a (r.low+i+1) || site b (r.low+i)

/-- For opposite-diagonal cells on levels d-1 and d+1, examine the
    intermediate cells on level d. Here r lies on level d+1. -/
def acrossOK (a middle : Level) (r : Segment) :=
  (List.range r.row.n).all fun i =>
    !(site a (r.low+i+1)) || site middle (r.low+i) || site middle (r.low+i+1)

def band (d : Nat) (a m b : Level) :=
  shape d m && m.all (lowerRank a b) &&
  m.all (alongOK a b) && b.all (acrossOK a m)

def checked : Nat → Level → Layout → Bool
  | _, _, [] => true
  | d, a, m::l => band d a m (l.headD []) && checked (d+1) m l

def links : Layout → Nat
  | [] => 0
  | m::l =>
    (m.map fun r => ((l.headD []).filter (touches r)).length).sum + links l

def roots (l : Layout) := (l.flatten.filter fun r => r.rank == 0).length

def DiskTest (l : Layout) :=
  checked 0 [] l = true ∧ roots l = 1 ∧ links l + 1 = l.flatten.length

instance (l : Layout) : Decidable (DiskTest l) := by
  unfold DiskTest
  infer_instance

theorem touches_iff (p q : Segment) (hp : 0<p.row.n) (hq : 0<q.row.n) :
    touches p q = true ↔
      ∃ i j, p.low ≤ i ∧ i < p.high ∧ q.low ≤ j ∧ j < q.high ∧ (i=j ∨ i=j+1) := by
  simp only [touches,decide_eq_true_eq,Segment.low,Segment.high]
  constructor
  · intro h
    refine ⟨max p.row.y q.row.y, min (q.row.y+q.row.n-1) (max p.row.y q.row.y),?_⟩
    omega
  · rintro ⟨i,j,g⟩
    omega

theorem site_iff (l : Level) (y : Nat) :
    site l y = true ↔ ∃ r∈l, r.low ≤ y ∧ y < r.high := by
  simp [site]

theorem along_iff (a b : Level) (r : Segment) :
    alongOK a b r = true ↔ ∀ y, r.low ≤ y → y+1 < r.high →
      site a (y+1) ∨ site b y := by
  simp only [alongOK,List.all_eq_true,List.mem_range,Bool.or_eq_true]
  unfold Segment.low Segment.high
  constructor
  · intro h y lo hi
    specialize h (y-r.row.y) (by omega)
    rwa [show r.row.y+(y-r.row.y)=y by omega] at h
  · intro h i hi
    apply h <;> omega

theorem across_iff (a m : Level) (r : Segment) :
    acrossOK a m r = true ↔ ∀ y, r.low ≤ y → y < r.high →
      site a (y+1) → site m y ∨ site m (y+1) := by
  simp only [acrossOK,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true]
  unfold Segment.low Segment.high
  constructor
  · intro h y lo hi t
    specialize h (y-r.row.y) (by omega)
    rw [show r.row.y+(y-r.row.y)=y by omega,t] at h
    simpa using h
  · intro h i hi
    by_cases z : site a (r.row.y+i+1) = true
    · specialize h (r.row.y+i) (by omega) (by omega) z
      simpa [z] using h
    · simp [z]

end Nets.Certificate
