import WindowViews

/-!
An unbounded strip of passes, viewed through the order restrictions of
the paper. Windows may use unrelated ranks away from their shared words.
Theorems below derive registration and its propagation, rather than
assuming either of them.
-/

namespace ThreeRows.Transmission

inductive Letter where
  | x | y | z
  deriving DecidableEq

def Letter.block : Letter → Block
  | .x => .X
  | .y => .Y
  | .z => .Z

def AllMoves := ∀ d e : Letter,
  Impossible (eastTest d.block e.block) ∧ Impossible (westTest d.block e.block)

structure Program where
  p : Nat
  tests : Nat
  forward : Nat → Bool
  tile : Nat → Nat → Letter

/-- The last interior guard. Guard slots 0 and K+1 are exterior. -/
def Program.K (f : Program) := 2*f.tests + 2

def Program.src (f : Program) (i : Nat) := if f.forward i then i else i+1
def Program.dst (f : Program) (i : Nat) := if f.forward i then i+1 else i

def Program.query (f : Program) (s i j : Nat) (east : Bool) : Test :=
  if 2 ≤ s ∧ s < f.K ∧ s%2 = 0 then
    let k := (s-2)/2
    let u := (f.tile k i).block
    let v := (f.tile k j).block
    if east then eastTest u v else westTest u v
  else if east then nextTest else prevTest

theorem query_impossible (casesOK : AllMoves) (f : Program) (s i j : Nat) (east : Bool) :
    Impossible (f.query s i j east) := by
  unfold Program.query
  split
  · cases east
    · exact (casesOK _ _).2
    · exact (casesOK _ _).1
  · cases east
    · exact no_prev
    · exact no_next

/-- Slot, pass, and guard cell, in normalized G coordinates. -/
abbrev Readings := Nat → Nat → Rank

def record (a : Readings) (s i j : Nat) := weave (a s i) (a s j)

def registered (a : Readings) (s i j : Nat) :=
  if s%2 = 0 then Up (record a s i j) else Up (record a s j i)

def singles (a : Readings) (s i j : Nat) :=
  [single (a s i), single (a (s+1) i), single (a s j), single (a (s+1) j)]

def Anchor (f : Program) (a : Readings) (i : Nat) :=
  let x := f.src i
  let y := f.dst i
  if i%2 = 0 then
    View (endTest true) (singles a f.K x y) [record a (f.K+1) y x]
  else View (endTest false) (singles a 0 x y) [record a 0 x y]

/-- These conditions mention raw ranks and page constraints only.
The last observation uses six terminals at each side of a test. -/
structure Atlas (f : Program) (a : Readings) : Prop where
  one : ∀ s i, s ≤ f.K+1 → i < f.p → View uniqueTest [] [single (a s i)]
  triple : ∀ s i j k, 1 ≤ s → s ≤ f.K → i < f.p → j < f.p → k < f.p →
    i ≠ j → j ≠ k → i ≠ k → Triple (a s i) (a s j) (a s k)
  joined : ∀ i, i+1 < f.p → Anchor f a i
  east : ∀ s i j, s < f.K → i < f.p → j < f.p → i ≠ j →
    View (f.query s i j true) (singles a s i j ++ [record a s i j]) [record a (s+1) j i]
  west : ∀ s i j, 1 ≤ s → s ≤ f.K → i < f.p → j < f.p → i ≠ j →
    View (f.query s i j false) (singles a s i j ++ [record a (s+1) j i]) [record a s i j]
  test : ∀ k i j, k < f.tests → i < f.p → j < f.p →
    f.tile k i = .x → f.tile k j = .y →
    View comparisonTest
      [(record a (2*k+2) j i).drop 36, (record a (2*k+3) i j).take 6] []

variable {f : Program} {a : Readings}

theorem Atlas.sorted (h : Atlas f a) {s i j} (hs : s ≤ f.K)
    (hi : i < f.p) (hj : j < f.p) : ∀ w ∈ singles a s i j, Up w := by
  have u := fun (k : Nat) (b : k ≤ f.K+1) => only_guard (h.one k i b hi)
  have v := fun (k : Nat) (b : k ≤ f.K+1) => only_guard (h.one k j b hj)
  simp only [singles, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨u s (by omega),u (s+1) (by omega),v s (by omega),v (s+1) (by omega)⟩

theorem Atlas.raw_east (h : Atlas f a) (casesOK : AllMoves) {s i j} (hs : s < f.K)
    (hi : i < f.p) (hj : j < f.p) (ne : i ≠ j) (w : Up (record a s i j)) :
    Up (record a (s+1) j i) := by
  have v := h.east s i j hs hi hj ne
  have u := h.sorted (Nat.le_of_lt hs) hi hj
  simpa using v.force (query_impossible casesOK f s i j true) (by
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact u z hz
    · exact (List.mem_singleton.mp hz).symm ▸ w)

theorem Atlas.raw_west (h : Atlas f a) (casesOK : AllMoves) {s i j} (lo : 1 ≤ s)
    (hs : s ≤ f.K) (hi : i < f.p) (hj : j < f.p) (ne : i ≠ j)
    (w : Up (record a (s+1) j i)) : Up (record a s i j) := by
  have v := h.west s i j lo hs hi hj ne
  have u := h.sorted hs hi hj
  simpa using v.force (query_impossible casesOK f s i j false) (by
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact u z hz
    · exact (List.mem_singleton.mp hz).symm ▸ w)

theorem Atlas.travel (h : Atlas f a) (moves : AllMoves) {i j s t}
    (hi : i < f.p) (hj : j < f.p) (ne : i ≠ j)
    (src : s ≤ f.K+1) (lo : 1 ≤ t) (dst : t ≤ f.K) (start : registered a s i j) :
    registered a t i j := by
  have right {u} (hu : u < f.K) : registered a u i j → registered a (u+1) i j := by
    unfold registered
    by_cases eu : u%2 = 0
    · rw [if_pos eu, if_neg (by omega)]
      exact h.raw_east moves hu hi hj ne
    · rw [if_neg eu, if_pos (by omega)]
      exact h.raw_east moves hu hj hi (Ne.symm ne)
  have left {u} (hl : 1 ≤ u) (hu : u ≤ f.K) :
      registered a (u+1) i j → registered a u i j := by
    unfold registered
    by_cases eu : u%2 = 0
    · rw [if_neg (by omega), if_pos eu]
      exact h.raw_west moves hl hu hi hj ne
    · rw [if_pos (by omega), if_neg eu]
      exact h.raw_west moves hl hu hj hi (Ne.symm ne)
  by_cases st : s ≤ t
  · induction t with
    | zero => omega
    | succ t ih =>
      by_cases eq : s = t+1
      · rw [← eq]; exact start
      by_cases zero : t = 0
      · have es : s = 0 := by omega
        subst s; subst t
        exact right (by omega) start
      exact right (by omega) (ih (by omega) (by omega) (by omega))
  · induction s with
    | zero => omega
    | succ s ih =>
      have here := left (u := s) (by omega) (by omega) start
      by_cases eq : s = t
      · rwa [← eq]
      exact ih (by omega) here (by omega)

theorem ends {i} (h : i+1 < f.p) :
    f.src i < f.p ∧ f.dst i < f.p ∧ f.src i ≠ f.dst i := by
  unfold Program.src Program.dst
  split <;> omega

theorem Atlas.adjacent (h : Atlas f a) (moves : AllMoves) {i t}
    (hi : i+1 < f.p) (lo : 1 ≤ t) (dst : t ≤ f.K) :
    registered a t (f.src i) (f.dst i) := by
  obtain ⟨x,y,d⟩ := ends hi
  have w := h.joined i hi
  unfold Anchor at w
  dsimp only at w
  split at w
  · have start := w.force no_right (h.sorted (Nat.le_refl f.K) x y)
    apply h.travel moves x y d (s := f.K+1) (by omega) lo dst
    rw [registered, if_neg (show (f.K+1)%2 ≠ 0 by unfold Program.K; omega)]
    simpa using start
  · have start := w.force no_left (h.sorted (Nat.zero_le f.K) x y)
    apply h.travel moves x y d (s := 0) (by omega) lo dst
    simpa [registered] using start

def read (a : Readings) (i : Nat) := a 2 i 0

theorem Atlas.all_linked (h : Atlas f a) (moves : AllMoves)
    {i j} (hi : i < f.p) (hj : j < f.p) (ne : i ≠ j) :
    Linked (a 2 i) (a 2 j) := by
  have two : 2 ≤ f.K := by unfold Program.K; omega
  apply connected (p := f.p) (u := a 2) _ (fun x y z => h.triple 2 x y z (by decide) two) i j hi hj ne
  intro k hk
  have hk' := h.adjacent moves hk (by decide) two
  simp only [registered, show 2%2 = 0 by decide, if_true, Program.src, Program.dst, record] at hk'
  unfold Linked
  split at hk'
  · exact .inl hk'
  · exact .inr hk'

theorem Atlas.distinct (h : Atlas f a) (moves : AllMoves) {i j}
    (hi : i < f.p) (hj : j < f.p) (ne : i ≠ j) : read a i ≠ read a j := by
  rcases h.all_linked moves hi hj ne with w | w
  · exact Nat.ne_of_lt (weave_first w)
  · exact Nat.ne_of_gt (weave_first w)

theorem Atlas.everywhere (h : Atlas f a) (moves : AllMoves) {i j s}
    (hi : i < f.p) (hj : j < f.p) (lt : read a i < read a j)
    (lo : 1 ≤ s) (hs : s ≤ f.K) : registered a s i j := by
  have ne : i ≠ j := fun eq => by subst j; exact Nat.lt_irrefl _ lt
  apply h.travel moves hi hj ne (s := 2) (by omega) lo hs
  rw [registered, if_pos (by decide)]
  rcases h.all_linked moves hi hj ne with w | w
  · exact w
  · exact False.elim (Nat.lt_asymm lt (weave_first w))

theorem Atlas.direction (h : Atlas f a) (moves : AllMoves) {i} (hi : i+1 < f.p) :
    read a (f.src i) < read a (f.dst i) := by
  have step := h.adjacent moves hi (t := 2) (by decide) (by unfold Program.K; omega)
  rw [registered, if_pos (by decide)] at step
  exact weave_first step

theorem Atlas.comparison (h : Atlas f a) (moves : AllMoves) {k i j}
    (hk : k < f.tests) (hi : i < f.p) (hj : j < f.p)
    (tx : f.tile k i = .x) (ty : f.tile k j = .y) : read a i < read a j := by
  have ne : i ≠ j := by intro e; subst j; rw [tx] at ty; contradiction
  have diff := h.distinct moves hi hj ne
  by_cases lt : read a j < read a i
  · have g := h.everywhere moves hj hi lt (s := 2*k+2) (by omega) (by unfold Program.K; omega)
    have u := h.everywhere moves hj hi lt (s := 2*k+3) (by omega) (by unfold Program.K; omega)
    rw [registered, if_pos (by omega)] at g
    rw [registered, if_neg (by omega)] at u
    have fail := (h.test k i j hk hi hj tx ty).force no_comparison (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨List.Pairwise.drop g, List.Pairwise.take u⟩)
    simp at fail
  · omega

end ThreeRows.Transmission
