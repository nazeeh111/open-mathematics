import Std

namespace SteinerPairing

abbrev Run := Nat × Nat
abbrev Matching := List Run

def choose {α} : Nat → List α → List (List α)
  | 0,_ => [[]]
  | _+1,[] => []
  | n+1,x::xs => ((choose n xs).map (x :: ·)) ++ choose (n+1) xs

private theorem choose_complete {α} {s l : List α} (h : s.Sublist l) :
    s ∈ choose s.length l := by
  induction h with
  | slnil => exact List.mem_cons_self
  | @cons s l a h ih =>
    cases s with
    | nil => simp [choose]
    | cons x xs => exact List.mem_append_right _ ih
  | cons₂ x h ih => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def ports := List.range 6
def pairs := ports.flatMap (fun i => ((List.range i).map (fun j => (j,i))))
def ends (m : Matching) := m.flatMap (fun (i,j) => [i,j])
def matchings := (choose 3 pairs).filter (fun m => decide ((ends m).Perm ports))

/-- A proposed orientation and ordering of the three outside intervals. -/
abbrev Schedule := Run × Run × Run
def normalize (r : Run) : Run := (min r.1 r.2, max r.1 r.2)
def used (t : Schedule) := [normalize t.1,normalize t.2.1,normalize t.2.2]
def orientations (r : Run) := [r,(r.2,r.1)]
def schedules (m : Matching) :=
  let pool := m.flatMap orientations
  pool.flatMap (fun a => pool.flatMap (fun b => pool.map (fun c => (a,b,c))))

/-- Ports 0,1,2 belong to A and 3,4,5 to B. Start outside, cross A
between the first interval and the middle, cross B between the middle
and the last, then end outside. -/
def fits (m : Matching) (t : Schedule) :=
  decide ((used t).Perm m) && t.1.2 < 3 && t.2.1.1 < 3 &&
    3 ≤ t.2.1.2 && 3 ≤ t.2.2.1

def itinerary (t : Schedule) :=
  [t.1.1,t.1.2,6,t.2.1.1,t.2.1.2,7,t.2.2.1,t.2.2.2]
def contact (m : Matching) (a b : Nat) :=
  let i := min a b
  let j := max a b
  if j < 6 then m.contains (i,j) else
  (i<3 && j==6) || (3≤i && i<6 && j==7)

def certificate (m : Matching) := ((schedules m).find? (fits m)).getD ((0,0),(0,0),(0,0))

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem table : matchings.length=15 ∧ matchings.Nodup ∧ ∀ m ∈ matchings,
    let t := certificate m
    let p := itinerary t
    fits m t = true ∧ p.Perm (List.range 8) ∧
      (p.zipWith (contact m) (p.drop 1)).all id = true := by
  decide +kernel

theorem three_intervals {m : Matching} (canonical : m.Sublist pairs) (three : m.length=3)
    (exactEnds : (ends m).Perm ports) :
    ∃ t : Schedule, (used t).Perm m ∧ t.1.2 < 3 ∧ t.2.1.1 < 3 ∧
      3 ≤ t.2.1.2 ∧ 3 ≤ t.2.2.1 ∧ (itinerary t).Perm (List.range 8) ∧
      ((itinerary t).zipWith (contact m) ((itinerary t).drop 1)).all id = true := by
  have sub := choose_complete canonical
  rw [three] at sub
  obtain ⟨fit,full,walk⟩ := table.2.2 m (List.mem_filter.mpr ⟨sub,by simpa using exactEnds⟩)
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at fit
  exact ⟨_,fit.1.1.1.1,fit.1.1.1.2,fit.1.1.2,fit.1.2,fit.2,full,walk⟩

#print axioms table
#print axioms three_intervals
end SteinerPairing
