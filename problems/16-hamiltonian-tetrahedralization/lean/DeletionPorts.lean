import Std

namespace DeletionPorts

abbrev Cell := List Nat
abbrev Pattern := List (List Nat)

/-- Canonical enumeration of disjoint exterior runs. At the first unused
port, omit it, use a single-ended run, or join it to a later unused port. -/
def patternsFuel : Nat → List Nat → List Pattern
  | _, [] => [[]]
  | 0, _::_ => []
  | k+1, a::ps =>
    patternsFuel k ps ++ (patternsFuel k ps).map ([a] :: ·) ++
    ps.flatMap (fun q => (patternsFuel k (ps.erase q)).map ([a,q] :: ·))

def patterns (ps : List Nat) := patternsFuel ps.length ps

/-- The abstract state for an arbitrary partial matching. none is unused,
some p at port p means a single end, and mutual choices at two different
ports mean the two ends of one interval. Symmetry is not needed for the
range bound below: normalization ignores already-consumed choices. -/
def encode (choice : Nat → Option Nat) : List Nat → Pattern
  | [] => []
  | a::ps =>
    match choice a with
    | none => encode choice ps
    | some q =>
      if q=a then [a] :: encode choice ps
      else if h : q ∈ ps then [a,q] :: encode choice (ps.erase q)
      else encode choice ps
termination_by ps => ps.length
decreasing_by all_goals simp_wf; all_goals try omega
              have e := (List.perm_cons_erase h).length_eq
              simp at e
              omega

private theorem encode_mem_aux (choice : Nat → Option Nat) (ps : List Nat) :
    ∀ k, ps.length ≤ k → encode choice ps ∈ patternsFuel k ps := by
  induction ps using (encode.induct choice) with
  | case1 => intro k hk; cases k <;> simp [encode,patternsFuel]
  | case2 a ps h ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k => simp [encode,h,patternsFuel,ih k (by simpa using hk)]
  | case3 a ps h ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k => simp [encode,h,patternsFuel,ih k (by simpa using hk)]
  | case4 a ps q h ne mem ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [encode,patternsFuel]
      simp only [h,ne,↓reduceIte,mem,List.mem_append,List.mem_flatMap,List.mem_map]
      refine Or.inr ⟨q,mem,_,ih k ?_,rfl⟩
      have eq := (List.perm_cons_erase mem).length_eq
      simp at hk eq
      omega
  | case5 a ps q h ne miss ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k => simp [encode,h,ne,miss,patternsFuel,ih k (by simpa using hk)]

theorem encode_mem (choice : Nat → Option Nat) (ps : List Nat) :
    encode choice ps ∈ patterns ps := encode_mem_aux choice ps ps.length (Nat.le_refl _)

/-- Labels A,B,c,y,v,x are 0,1,2,3,4,5. -/
def ports : List Cell := [[0,2,3],[1,2,3],[0,1,4],[0,3,4],[1,3,4]]
def roof : List Cell := ports.map (· ++ [5])
def two : List Cell := [[0,1,2,3],[0,1,3,4]]
def three : List Cell := [[0,1,2,4],[0,2,3,4],[1,2,3,4]]

def nodes (m : List Cell) (s : Pattern) := List.range m.length ++ s.flatten.map (m.length+·)
def edge (m : List Cell) (s : Pattern) (i j : Nat) : Bool :=
  if i<m.length then
    if j<m.length then ((m.getD i []).filter (m.getD j []).contains).length == 3
    else (ports.getD (j-m.length) []).all (m.getD i []).contains
  else if j<m.length then (ports.getD (i-m.length) []).all (m.getD j []).contains
  else i != j && s.any (fun seg => seg.contains (i-m.length) && seg.contains (j-m.length))

def walk (adj : Nat → Nat → Bool) : List Nat → Prop
  | a::b::xs => adj a b = true ∧ walk adj (b::xs)
  | _ => True

def search (adj : Nat → Nat → Bool) : Nat → (Nat → Bool) → List Nat → Bool
  | 0, _, _ => true
  | k+1, accept, pool => pool.any (fun v => accept v && search adj k (adj v) (pool.erase v))

private theorem search_iff (adj : Nat → Nat → Bool) (n : Nat) (l : List Nat)
    (len : l.length=n) (accept : Nat → Bool) :
    search adj n accept l = true ↔
      ∃ w, w.Perm l ∧ walk adj w ∧ (∀ a t, w=a::t → accept a = true) := by
  induction n generalizing l accept with
  | zero =>
    have e := List.length_eq_zero_iff.mp len
    subst l
    simp [search,walk]
  | succ k ih =>
    simp only [search,List.any_eq_true,Bool.and_eq_true]
    constructor
    · rintro ⟨v,hv,hfirst,rest⟩
      have eq := List.perm_cons_erase hv
      have rem : (l.erase v).length = k := by have := eq.length_eq; simp at this; omega
      obtain ⟨t,ht,path,entry⟩ := (ih _ rem _).mp rest
      refine ⟨v::t,(ht.cons v).trans eq.symm,?_,?_⟩
      · cases t with
        | nil => trivial
        | cons b tail => exact ⟨entry b tail rfl,path⟩
      · rintro _ _ h
        cases h
        exact hfirst
    · rintro ⟨w,hw,walks,entry⟩
      cases w with
      | nil => simp at hw; subst l; simp at len
      | cons a t =>
        obtain ⟨ha,ht⟩ := List.cons_perm_iff_perm_erase.mp hw
        have rem : (l.erase a).length=k := by
          have := ht.length_eq
          have := hw.length_eq
          simp at *
          omega
        refine ⟨a,ha,entry a t rfl,(ih _ rem _).mpr ⟨t,ht,?_,?_⟩⟩
        · cases t with
          | nil => trivial
          | cons b tail => exact walks.2
        · rintro _ _ rfl
          exact walks.1

def trace (m : List Cell) (s : Pattern) : Bool :=
  let vs := nodes m s
  search (edge m s) vs.length (fun _ => true) vs

theorem trace_iff (m : List Cell) (s : Pattern) : trace m s = true ↔
    ∃ w, w.Perm (nodes m s) ∧ walk (edge m s) w := by
  unfold trace
  simpa using search_iff (edge m s) _ _ rfl (fun _ => true)

def states := patterns (List.range 5)
def exceptions : List Pattern :=
  [[[0],[2,4],[3]], [[0,3],[2],[4]], [[1],[2,3],[4]], [[1,4],[2],[3]]]
def failsTwo (s : Pattern) := trace roof s && !trace two s
def failsBoth (s : Pattern) := failsTwo s && !trace three s

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem classification : states.length = 142 ∧ states.Nodup ∧
    (states.filter failsTwo).length = 21 ∧ (states.filter failsBoth).Perm exceptions := by
  decide +kernel

theorem exact_failures (choice : Nat → Option Nat) :
    let s := encode choice (List.range 5)
    failsBoth s = true ↔ s ∈ exceptions := by
  dsimp only
  have mem := encode_mem choice (List.range 5)
  have h := (classification.2.2.2.mem_iff (a := encode choice (List.range 5)))
  simpa [List.mem_filter,states,mem] using h

theorem at_most_two_runs (choice : Nat → Option Nat) :
    let s := encode choice (List.range 5)
    s.length ≤ 2 → trace roof s = true → trace two s = true ∨ trace three s = true := by
  dsimp only
  intro short yes
  cases h : trace two (encode choice (List.range 5))
  · right
    cases k : trace three (encode choice (List.range 5))
    · have no := (exact_failures choice).mp (by simp [failsBoth,failsTwo,yes,h,k])
      have long : ∀ s ∈ exceptions, s.length=3 := by decide
      have := long _ no
      omega
    · rfl
  · exact Or.inl rfl

/-- Even if only the original two-cell filling is available, all-paired
exterior intervals preserve the existence of a free-end spanning path. -/
theorem paired_to_two (choice : Nat → Option Nat) :
    let s := encode choice (List.range 5)
    (∀ run ∈ s, run.length = 2) → trace roof s = true → trace two s = true := by
  dsimp only
  intro paired roofPath
  have check : ∀ s ∈ states.filter failsTwo, s.any (fun run => run.length != 2) = true := by
    decide +kernel
  cases h : trace two (encode choice (List.range 5))
  · have mem := encode_mem choice (List.range 5)
    have bad : failsTwo (encode choice (List.range 5)) = true := by simp [failsTwo,roofPath,h]
    obtain ⟨r,hr,ne⟩ := List.any_eq_true.mp (check _ (List.mem_filter.mpr ⟨mem,bad⟩))
    simp [paired r hr] at ne
  · rfl

def endsAt (t : Nat) : List Nat → Prop
  | [] => False
  | [v] => v=t
  | _::v::tail => endsAt t (v::tail)

private theorem end_mem (t : Nat) : ∀ w, endsAt t w → t ∈ w
  | [], h => False.elim h
  | [v],h => by change v=t at h; simp [h]
  | a::v::tail,h => List.mem_cons_of_mem a (end_mem t (v::tail) h)

private theorem sink_spec (adj : Nat → Nat → Bool) (t : Nat) :
    ∀ w, w.Nodup → t ∈ w →
    (walk (fun a b => a != t && adj a b) w ↔ walk adj w ∧ endsAt t w)
  | [],_,hit => by simp at hit
  | [v],_,hit => by simp at hit; simp [walk,endsAt,hit]
  | a::b::tail,nd,hit => by
    rcases List.nodup_cons.mp nd with ⟨notIn,rest⟩
    by_cases eq : a=t
    · subst a
      have last : ¬endsAt t (b::tail) := fun h => notIn (end_mem _ _ h)
      simp [walk,endsAt,last]
    · have there : t ∈ b::tail := (List.mem_cons.mp hit).resolve_left (Ne.symm eq)
      simp [walk,endsAt,eq,sink_spec adj t (b::tail) rest there,and_assoc]

/-- For a genuine cycle use at least three nodes. Root it at the first
interior tetrahedron (node 0). The prospective closing neighbor is
declared a sink during the path search so its outgoing step is the closure. -/
def cycle (m : List Cell) (s : Pattern) : Bool :=
  let vs := nodes m s
  let adj := edge m s
  2 < vs.length && vs.any (fun t => adj t 0 &&
    search (fun a b => a != t && adj a b) vs.length (· == 0) vs)

theorem cycle_iff (m : List Cell) (s : Pattern) (distinct : (nodes m s).Nodup) :
    cycle m s = true ↔ 2 < (nodes m s).length ∧
      ∃ t ∈ nodes m s, edge m s t 0 = true ∧ ∃ w, w.Perm (nodes m s) ∧
        (walk (edge m s) w ∧ endsAt t w) ∧ (∀ a tail, w=a::tail → a=0) := by
  simp only [cycle,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
  apply and_congr_right
  intro _
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  apply and_congr_right
  intro _
  rw [search_iff _ _ _ rfl]
  apply exists_congr
  intro w
  apply and_congr_right
  intro hw
  rw [sink_spec _ _ _ (hw.nodup_iff.mpr distinct) (hw.mem_iff.mpr ht)]
  simp

def cycleExceptions : List Pattern := [[[0,3],[2,4]],[[1,4],[2,3]]]

theorem cycle_classification :
    (states.filter (cycle roof)).length = 20 ∧
    (states.filter (fun s => cycle roof s && !cycle two s && !cycle three s)).Perm cycleExceptions ∧
    ∀ s ∈ states.filter (cycle roof), s.all (fun run => run.length == 2) = true := by
  decide +kernel

theorem roof_cycle_to_two_path (choice : Nat → Option Nat) :
    let s := encode choice (List.range 5)
    cycle roof s = true → trace two s = true := by
  dsimp only
  intro hc
  have result : ∀ s ∈ states.filter (cycle roof), trace two s = true := by decide +kernel
  exact result _ (List.mem_filter.mpr ⟨encode_mem choice _,hc⟩)

#print axioms classification
#print axioms trace_iff
#print axioms at_most_two_runs
#print axioms paired_to_two
#print axioms cycle_iff
#print axioms cycle_classification
#print axioms roof_cycle_to_two_path
end DeletionPorts
