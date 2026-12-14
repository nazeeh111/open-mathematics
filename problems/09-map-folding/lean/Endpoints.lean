import Transmission
import Ports

/-! Recovery of the two pages of the strip from physical row-A paths. -/

namespace ThreeRows.Transmission
open Ports

def early (u : Rank) := (guardWord.take 20).map u
def late (u : Rank) := (guardWord.drop 1).map u

private theorem upto_last {u v : Rank} (h : Up (weave u v)) :
    ∀ x ∈ early u ++ early v, x < u 20 ∧ x < v 20 := by
  let p := fun j => if j%2 == 0 then [u j,v j] else [v j,u j]
  change Up ((guardWord.take 20).flatMap p ++ [u 20,v 20]) at h
  intro x hx
  have hm : x ∈ (guardWord.take 20).flatMap p := by
    apply List.mem_flatMap.mpr
    rcases List.mem_append.mp hx with a|a
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp a
      exact ⟨j,hj,by unfold p; split <;> simp⟩
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp a
      exact ⟨j,hj,by unfold p; split <;> simp⟩
  have cut := (List.pairwise_append.mp h).2.2 x hm
  exact ⟨cut _ (by simp),cut _ (by simp)⟩

private theorem from_first {u v : Rank} (h : Up (weave u v)) :
    ∀ x ∈ late u ++ late v, u 0 < x ∧ v 0 < x := by
  let p := fun j => if j%2 == 0 then [u j,v j] else [v j,u j]
  change Up ([u 0,v 0] ++ (guardWord.drop 1).flatMap p) at h
  intro x hx
  have hm : x ∈ (guardWord.drop 1).flatMap p := by
    apply List.mem_flatMap.mpr
    rcases List.mem_append.mp hx with a|a
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp a
      exact ⟨j,hj,by unfold p; split <;> simp⟩
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp a
      exact ⟨j,hj,by unfold p; split <;> simp⟩
  have cut := (List.pairwise_append.mp h).2.2
  exact ⟨cut _ (by simp) x hm,cut _ (by simp) x hm⟩

private theorem outer_first {u : Rank} (h : Up (single u)) :
    ∀ x ∈ single u, u 0 ≤ x := by
  change Up (u 0 :: late u) at h
  intro x hx
  change x ∈ u 0 :: late u at hx
  rcases List.mem_cons.mp hx with e|e
  · exact Nat.le_of_eq e.symm
  · exact Nat.le_of_lt (List.rel_of_pairwise_cons h e)

private theorem outer_last {u : Rank} (h : Up (single u)) :
    ∀ x ∈ single u, x ≤ u 20 := by
  change Up (early u ++ [u 20]) at h
  intro x hx
  change x ∈ early u ++ [u 20] at hx
  rcases List.mem_append.mp hx with e|e
  · exact Nat.le_of_lt ((List.pairwise_append.mp h).2.2 x e (u 20) (by simp))
  · exact Nat.le_of_eq (List.mem_singleton.mp e)

def port (f : Program) (a : Readings) (left : Bool) (i : Nat) :=
  if left then a 1 i 20 else a f.K i 0

/-- The internal ranks on two arms of one path, listed from the ports
towards the physical join. Addresses in g use the reflected row number. -/
def legs (f : Program) (a : Readings) (left : Bool) (i : Nat) : List Edge :=
  let cells := fun s j => (a s i j,a s (i+1) j)
  if left then
    [19,18,17,16,15,14].map (cells 1) ++ [6,5,4,3,2,1,0].map (cells 0)
  else
    [1,2,3,4,5,6].map (cells f.K) ++ [14,15,16,17,18,19,20].map (cells (f.K+1))

def book (e : Edge) : List Edge → List Edge × List Edge
  | [] => ([e], [])
  | (x,y) :: rest =>
    let paths := book (x,y) rest
    ((e.1,x) :: (e.2,y) :: paths.2, paths.1)

theorem book_path (e : Edge) (s : List Edge) :
    Path e.1 e.2 (book e s).1 (book e s).2 (Ports.ends s) := by
  induction s generalizing e with
  | nil => exact .join _ _
  | cons v t ih =>
    rcases v with ⟨x,y⟩
    exact .extend _ _ (ih (x,y))

def pageEdges (f : Program) (a : Readings) (left : Bool) (i : Nat) :=
  book (port f a left i,port f a left (i+1)) (legs f a left i)

def separate (s t : List Edge) := ∀ e ∈ s, ∀ g ∈ t, EvenPair e g

structure Boundary (f : Program) (a : Readings) : Prop where
  -- The row-C arrow at each of the two cuts.
  outer : ∀ i, i < f.p → a 0 i 20 < a 1 i 0 ∧ a f.K i 20 < a (f.K+1) i 0
  paths : ∀ i j, i+1 < f.p → j+1 < f.p → i ≠ j → i%2 = j%2 →
    let side := i%2 == 1
    let s := pageEdges f a side i
    let t := pageEdges f a side j
    separate s.1 t.1 ∧ separate s.2 t.2

variable {f : Program} {a : Readings}

private theorem linked_slot (h : Atlas f a) (moves : AllMoves) {s i j}
    (lo : 1 ≤ s) (hi : s ≤ f.K) (ip : i < f.p) (jp : j < f.p) (ne : i ≠ j) :
    Linked (a s i) (a s j) := by
  have d := h.distinct moves ip jp ne
  by_cases lt : read a i < read a j
  · have w := h.everywhere moves ip jp lt lo hi
    unfold registered at w
    split at w
    · exact .inl w
    · exact .inr w
  · have w := h.everywhere moves jp ip (by omega) lo hi
    unfold registered at w
    split at w
    · exact .inr w
    · exact .inl w

private theorem side_rank (h : Atlas f a) (moves : AllMoves) {i j}
    (ip : i < f.p) (jp : j < f.p) (lt : read a i < read a j) :
    port f a true j < port f a true i ∧ port f a false i < port f a false j := by
  have w := h.everywhere moves ip jp lt (s := 1) (by decide) (by unfold Program.K; omega)
  have z := h.everywhere moves ip jp lt (s := f.K) (by unfold Program.K; omega) (by omega)
  rw [registered, if_neg (by decide)] at w
  rw [registered, if_pos (by unfold Program.K; omega)] at z
  exact ⟨weave_last w,weave_first z⟩

theorem port_cmp (h : Atlas f a) (moves : AllMoves) (left : Bool) {i j}
    (ip : i < f.p) (jp : j < f.p) (ne : i ≠ j) :
    decide (port f a left i < port f a left j) = (decide (read a i < read a j) ^^ left) := by
  have d := h.distinct moves ip jp ne
  by_cases lt : read a i < read a j
  · have t := side_rank h moves ip jp lt
    cases left <;> simp [lt,t.2,Nat.not_lt_of_ge (Nat.le_of_lt t.1)]
  · have t := side_rank h moves jp ip (by omega)
    cases left <;> simp [lt,t.1,Nat.not_lt_of_ge (Nat.le_of_lt t.2)]

private theorem low_arms (h : Atlas f a) (B : Boundary f a) (moves : AllMoves)
    {i j} (ip : i < f.p) (jp : j < f.p) (ne : i ≠ j) :
    (∀ z ∈ early (a 1 i), z < a 1 j 20) ∧ (∀ z ∈ single (a 0 i), z < a 1 j 20) := by
  have link := linked_slot h moves (s := 1) (by decide) (by unfold Program.K; omega) ip jp ne
  have first : ∀ z ∈ early (a 1 i), z < a 1 j 20 := by
    intro z hz
    rcases link with l|l
    · exact (upto_last l z (List.mem_append_left _ hz)).2
    · exact (upto_last l z (List.mem_append_right _ hz)).1
  refine ⟨first, ?_⟩
  intro z hz
  have old := outer_last (only_guard (h.one 0 i (by omega) ip)) z hz
  have mid := (B.outer i ip).1
  have top := first (a 1 i 0) (List.mem_map.mpr ⟨0,by decide,rfl⟩)
  omega

private theorem high_arms (h : Atlas f a) (B : Boundary f a) (moves : AllMoves)
    {i j} (ip : i < f.p) (jp : j < f.p) (ne : i ≠ j) :
    (∀ z ∈ late (a f.K i), a f.K j 0 < z) ∧
    (∀ z ∈ single (a (f.K+1) i), a f.K j 0 < z) := by
  have link := linked_slot h moves (s := f.K) (by unfold Program.K; omega) (by omega) ip jp ne
  have first : ∀ z ∈ late (a f.K i), a f.K j 0 < z := by
    intro z hz
    rcases link with l|l
    · exact (from_first l z (List.mem_append_left _ hz)).2
    · exact (from_first l z (List.mem_append_right _ hz)).1
  refine ⟨first, ?_⟩
  intro z hz
  have old := outer_first (only_guard (h.one (f.K+1) i (by omega) ip)) z hz
  have mid := (B.outer i ip).2
  have bottom := first (a f.K i 20) (List.mem_map.mpr ⟨20,by decide,rfl⟩)
  omega

private theorem leg_member {l : List Edge} {x : Nat} (hx : x ∈ Ports.ends l) :
    ∃ e ∈ l, x = e.1 ∨ x = e.2 := by
  induction l with
  | nil => simp [Ports.ends] at hx
  | cons e l ih =>
    rcases e with ⟨a,b⟩
    simp only [Ports.ends, List.mem_cons] at hx
    rcases hx with rfl|rfl|k
    · exact ⟨_, .head _, .inl rfl⟩
    · exact ⟨_, .head _, .inr rfl⟩
    · obtain ⟨p,hp,eq⟩ := ih k
      exact ⟨p,List.mem_cons_of_mem _ hp,eq⟩

private theorem relative (h : Atlas f a) (B : Boundary f a) (moves : AllMoves)
    (left : Bool) {i j} (ip : i+1 < f.p) (jp : j < f.p) (ne : i ≠ j) (next : i+1 ≠ j)
    (x : Nat) (hx : x ∈ Ports.ends (legs f a left i)) :
    if left then x < port f a left j else port f a left j < x := by
  obtain ⟨e,he,eq⟩ := leg_member hx
  have smaller : i < f.p := by omega
  cases left
  · have h₁ := high_arms h B moves smaller jp ne
    have h₂ := high_arms h B moves ip jp next
    change a f.K j 0 < x
    simp only [legs, Bool.false_eq_true, if_false, List.mem_append] at he
    rcases he with he|he
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
      have incl : ∀ z ∈ [1,2,3,4,5,6], z ∈ guardWord.drop 1 := by decide
      rcases eq with rfl|rfl
      · exact h₁.1 _ (List.mem_map.mpr ⟨z,incl z hz,rfl⟩)
      · exact h₂.1 _ (List.mem_map.mpr ⟨z,incl z hz,rfl⟩)
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
      have incl : ∀ z ∈ [14,15,16,17,18,19,20], z ∈ guardWord := by decide
      rcases eq with rfl|rfl
      · exact h₁.2 _ (List.mem_map.mpr ⟨z,incl z hz,rfl⟩)
      · exact h₂.2 _ (List.mem_map.mpr ⟨z,incl z hz,rfl⟩)
  · have h₁ := low_arms h B moves smaller jp ne
    have h₂ := low_arms h B moves ip jp next
    change x < a 1 j 20
    simp only [legs, if_true, List.mem_append] at he
    rcases he with he|he
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
      have incl : ∀ z ∈ [19,18,17,16,15,14], z ∈ guardWord.take 20 := by decide
      rcases eq with rfl|rfl
      · exact h₁.1 _ (List.mem_map.mpr ⟨z,incl z hz,rfl⟩)
      · exact h₂.1 _ (List.mem_map.mpr ⟨z,incl z hz,rfl⟩)
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
      have incl : ∀ z ∈ [6,5,4,3,2,1,0], z ∈ guardWord := by decide
      rcases eq with rfl|rfl
      · exact h₁.2 _ (List.mem_map.mpr ⟨z,incl z hz,rfl⟩)
      · exact h₂.2 _ (List.mem_map.mpr ⟨z,incl z hz,rfl⟩)

theorem port_even (h : Atlas f a) (B : Boundary f a) (moves : AllMoves) {i j}
    (ip : i+1 < f.p) (jp : j+1 < f.p) (ne : i ≠ j) (eq : i%2 = j%2) :
    let left := i%2 == 1
    EvenPair (port f a left i, port f a left (i+1)) (port f a left j, port f a left (j+1)) := by
  let left := i%2 == 1
  have pages := B.paths i j ip jp ne eq
  apply path_ports (book_path (port f a left i, port f a left (i+1)) (legs f a left i))
    (book_path (port f a left j, port f a left (j+1)) (legs f a left j)) pages.1 pages.2
  · intro x hx
    have z := relative h B moves left jp (j := i) (by omega) (by omega) (by omega) x hx
    have z' := relative h B moves left jp ip (by omega) (by omega) x hx
    by_cases same : left = true
    · rw [if_pos same] at z z'; omega
    · rw [if_neg same] at z z'; omega
  · intro x hx
    have z := relative h B moves left ip (j := j) (by omega) (by omega) (by omega) x hx
    have z' := relative h B moves left ip jp (by omega) (by omega) x hx
    by_cases same : left = true
    · rw [if_pos same] at z z'; omega
    · rw [if_neg same] at z z'; omega

private theorem flip_four (x y z u v : Bool) :
    (((x ^^ v) ^^ (y ^^ v)) ^^ ((z ^^ v) ^^ (u ^^ v))) = ((x ^^ y) ^^ (z ^^ u)) := by
  cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> rfl

theorem read_even (h : Atlas f a) (B : Boundary f a) (moves : AllMoves)
    {i j} (ip : i+1 < f.p) (jp : j+1 < f.p) (ne : i ≠ j) (eq : i%2 = j%2) :
    EvenPair (read a i, read a (i+1)) (read a j, read a (j+1)) := by
  let left := i%2 == 1
  have pair := port_even h B moves ip jp ne eq
  simp only [EvenPair, mix, parity, Bool.xor_false] at pair ⊢
  rw [port_cmp h moves left (i := i) (j := j) (by omega) (by omega) ne,
      port_cmp h moves left (i := i) (by omega) jp (by omega),
      port_cmp h moves left ip (j := j) (by omega) (by omega),
      port_cmp h moves left ip jp (by omega), flip_four] at pair
  exact pair

/-- Strip conditions on the recovered ranks. -/
structure FeasibleReading (f : Program) (r : Rank) : Prop where
  distinct : ∀ i j, i < f.p → j < f.p → i ≠ j → r i ≠ r j
  directions : ∀ i, i+1 < f.p → r (f.src i) < r (f.dst i)
  pages : ∀ i j, i+1 < f.p → j+1 < f.p → i ≠ j → i%2 = j%2 →
    EvenPair (r i, r (i+1)) (r j, r (j+1))
  tests : ∀ k i j, k < f.tests → i < f.p → j < f.p →
    f.tile k i = .x → f.tile k j = .y → r i < r j

theorem project (h : Atlas f a) (B : Boundary f a) (moves : AllMoves) :
    FeasibleReading f (read a) :=
  ⟨fun _ _ hi hj ne => h.distinct moves hi hj ne,
   fun _ hi => h.direction moves hi, fun _ _ ip jp ne eq => read_even h B moves ip jp ne eq,
   fun _ _ _ hk hi hj tx ty => h.comparison moves hk hi hj tx ty⟩

end ThreeRows.Transmission
