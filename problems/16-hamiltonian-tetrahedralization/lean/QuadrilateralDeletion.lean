import Std

namespace QuadrilateralDeletion

abbrev Run := Nat × Nat
abbrev Pattern := List Run
def pairs : Pattern := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def used (s : Pattern) := s.flatMap (fun p => [p.1,p.2])

def subsets {α} : List α → List (List α)
  | [] => [[]]
  | a::xs => let rest := subsets xs; rest ++ rest.map (a :: ·)

private theorem subsets_complete {α} {s xs : List α} (h : s.Sublist xs) :
    s ∈ subsets xs := by
  induction h with
  | slnil => simp [subsets]
  | cons a _ ih => exact List.mem_append_left _ ih
  | cons₂ a _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def states := (subsets pairs).filter (fun s => decide (used s).Nodup)

/-- Interior nodes have labels below 4. Each used port p contributes a
distinct exterior node 4+p. Each pair of such nodes is an intact interval. -/
inductive Kind
  | rim | triangleLeaf | diagonal0 | diagonal1 | lost | attached
  deriving DecidableEq

def size : Kind → Nat
  | .rim | .triangleLeaf => 4
  | .lost => 1
  | _ => 2

def nodes (k : Kind) (s : Pattern) := List.range (size k) ++ (used s).map (4+·)

def internalEdge (k : Kind) (i j : Nat) := match k with
  | .rim => (i+1)%4 == j || (j+1)%4 == i
  | .triangleLeaf => (i<3 && j<3 && i != j) || (min i j == 2 && max i j == 3)
  | _ => i != j

/-- The lost-port model leaves all exterior nodes in place. Its port 3
simply has no interior owner. In the attached model port 3 belongs to V. -/
def owner (k : Kind) (port : Nat) : Option Nat := match k with
  | .rim | .triangleLeaf => some port
  | .diagonal0 => some (if port<2 then 0 else 1)
  | .diagonal1 => some (if port==0 || port==3 then 0 else 1)
  | .lost => if port==3 then none else some 0
  | .attached => some (if port==3 then 1 else 0)

def edge (k : Kind) (s : Pattern) (i j : Nat) : Bool :=
  if i<4 then
    if j<4 then internalEdge k i j else owner k (j-4) == some i
  else if j<4 then owner k (i-4) == some j
  else s.contains (min i j - 4,max i j - 4)

def through (adj : Nat → Nat → Bool) (p : List Nat) :=
  (p.zipWith adj (p.drop 1)).all id

def insertEverywhere (a : Nat) : List Nat → List (List Nat)
  | [] => [[a]]
  | b::tail => (a::b::tail) :: (insertEverywhere a tail).map (b :: ·)
def orders : List Nat → List (List Nat)
  | [] => [[]]
  | a::tail => (orders tail).flatMap (insertEverywhere a)

private theorem member_insert (a : Nat) (pre post : List Nat) :
    pre ++ a::post ∈ insertEverywhere a (pre++post) := by
  induction pre with
  | nil => cases post <;> simp [insertEverywhere]
  | cons b tail ih =>
    simp only [List.cons_append,insertEverywhere,List.mem_cons,List.mem_map]
    exact Or.inr ⟨_,ih,rfl⟩

private theorem orders_complete {w l : List Nat} (h : w.Perm l) : w ∈ orders l := by
  induction l generalizing w with
  | nil => simpa [orders] using h
  | cons a l ih =>
    obtain ⟨ha,_⟩ := List.cons_perm_iff_perm_erase.mp h.symm
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem ha
    exact List.mem_flatMap.mpr ⟨_,ih ((List.perm_middle.symm.trans h).cons_inv),member_insert _ _ _⟩

private theorem insert_sound (a : Nat) (l : List Nat) :
    ∀ t ∈ insertEverywhere a l, t.Perm (a::l) := by
  induction l with
  | nil => intro t h; simpa [insertEverywhere] using h
  | cons b rest ih =>
    intro t h
    simp only [insertEverywhere,List.mem_cons,List.mem_map] at h
    rcases h with rfl | ⟨u,hu,rfl⟩
    · exact .refl _
    · exact ((ih u hu).cons b).trans (List.Perm.swap _ _ _)

private theorem orders_sound (l : List Nat) : ∀ t ∈ orders l, t.Perm l := by
  induction l with
  | nil => intro t h; simpa [orders] using h
  | cons a rest ih =>
    intro t h
    obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp h
    exact (insert_sound a u t ht).trans ((ih _ hu).cons a)

def path (k : Kind) (s : Pattern) :=
  ((orders (nodes k s)).find? (through (edge k s))).getD []

def pathOK (k : Kind) (s : Pattern) : Prop :=
  let p := path k s
  p.Perm (nodes k s) ∧ p.Nodup ∧ through (edge k s) p = true

/-- Root the cyclic order at 0, and explicitly require the last-to-first
edge and all consecutive edges. A cycle has at least three vertices. -/
def closed (k : Kind) (s : Pattern) (tail : List Nat) :=
  2 ≤ tail.length && through (edge k s) (0::tail++[0])
def hasCycle (k : Kind) (s : Pattern) :=
  (orders ((nodes k s).drop 1)).any (closed k s)

theorem cycle_spec (k : Kind) (s : Pattern) :
    hasCycle k s = true ↔ ∃ t, t.Perm ((nodes k s).drop 1) ∧ closed k s t = true := by
  unfold hasCycle
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t,mem,ok⟩
    exact ⟨t,orders_sound _ _ mem,ok⟩
  · rintro ⟨t,ht,hc⟩
    exact ⟨t,orders_complete ht,hc⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem all_repairs : states.Nodup ∧ states.length=10 ∧
    ∀ s ∈ states, pathOK .diagonal0 s ∧ pathOK .diagonal1 s ∧
      pathOK .lost s ∧ pathOK .attached s := by
  unfold pathOK
  decide +kernel

theorem repair_arbitrary {s : Pattern} (canonical : s.Sublist pairs) (disjoint : (used s).Nodup) :
    pathOK .diagonal0 s ∧ pathOK .diagonal1 s ∧ pathOK .lost s ∧ pathOK .attached s :=
  all_repairs.2.2 s (List.mem_filter.mpr ⟨subsets_complete canonical,by simpa using disjoint⟩)

theorem roof_counts :
    (states.filter (hasCycle .rim)).length = 8 ∧
    (states.filter (hasCycle .triangleLeaf)).length = 4 := by decide +kernel

#print axioms repair_arbitrary
#print axioms cycle_spec
#print axioms roof_counts
end QuadrilateralDeletion
