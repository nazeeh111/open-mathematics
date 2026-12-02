import Std

set_option autoImplicit false

namespace DegreeFourSlopes

/-- A finite simple graph, with each neighborhood enumerated without repetition. -/
structure Graph (V : Type) where
  vertices : List V
  covers : ∀ v, v ∈ vertices
  neighbors : V → List V
  nodup : ∀ v, (neighbors v).Nodup
  loopless : ∀ v, v ∉ neighbors v
  symm : ∀ u v, u ∈ neighbors v ↔ v ∈ neighbors u

def Graph.Adj {V : Type} (G : Graph V) (u v : V) : Prop := v ∈ G.neighbors u

def Graph.degree {V : Type} (G : Graph V) (v : V) : Nat := (G.neighbors v).length

/-- An injective map preserving and reflecting adjacency. -/
structure Induced {V W : Type} (G : Graph V) (H : Graph W) where
  map : V → W
  injective : ∀ {u v}, map u = map v → u = v
  adj : ∀ u v, H.Adj (map u) (map v) ↔ G.Adj u v

def Induced.refl {V : Type} (G : Graph V) : Induced G G :=
  ⟨id, fun h => h, fun _ _ => Iff.rfl⟩

def Induced.comp {U V W : Type} {G : Graph U} {H : Graph V} {J : Graph W}
    (f : Induced G H) (g : Induced H J) : Induced G J :=
  ⟨g.map ∘ f.map, fun h => f.injective (g.injective h),
    fun u v => (g.adj (f.map u) (f.map v)).trans (f.adj u v)⟩

/-- Two disjoint copies, joined at corresponding vertices whose degrees are below k. -/
def doubleNeighbors {V : Type} (G : Graph V) (k : Nat) (v : Bool × V) :
    List (Bool × V) :=
  let within := (G.neighbors v.2).map (fun w => (v.1, w))
  if G.degree v.2 < k then (!v.1, v.2) :: within else within

theorem mem_doubleNeighbors {V : Type} (G : Graph V) (k : Nat) (v w : Bool × V) :
    w ∈ doubleNeighbors G k v ↔
      (w.1 = v.1 ∧ w.2 ∈ G.neighbors v.2) ∨
      (w.1 = !v.1 ∧ w.2 = v.2 ∧ G.degree v.2 < k) := by
  rcases v with ⟨b, v⟩
  rcases w with ⟨c, w⟩
  cases b <;> cases c <;> by_cases h : G.degree v < k <;>
    simp [doubleNeighbors, h, List.mem_map, Prod.mk.injEq, eq_comm, or_comm]

def double {V : Type} (G : Graph V) (k : Nat) : Graph (Bool × V) where
  vertices := G.vertices.map (fun v => (false, v)) ++ G.vertices.map (fun v => (true, v))
  covers := by
    rintro ⟨b, v⟩
    cases b <;> simp [List.mem_map, G.covers]
  neighbors := doubleNeighbors G k
  nodup := by
    rintro ⟨b, v⟩
    have hcopy : ((G.neighbors v).map (fun w => (b, w))).Nodup := by
      exact List.Pairwise.map _ (fun _ _ hne heq => hne (congrArg Prod.snd heq)) (G.nodup v)
    by_cases h : G.degree v < k
    · cases b <;> simpa [doubleNeighbors, h, List.nodup_cons, List.mem_map] using hcopy
    · simpa [doubleNeighbors, h] using hcopy
  loopless := by
    intro v
    rw [mem_doubleNeighbors]
    rcases v with ⟨b, v⟩
    cases b <;> simp [G.loopless]
  symm := by
    rintro ⟨b, u⟩ ⟨c, v⟩
    simp only [mem_doubleNeighbors]
    cases b <;> cases c <;> simp [G.symm, and_congr_right_iff] <;>
      (constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩)

theorem degree_double {V : Type} (G : Graph V) (k : Nat) (v : Bool × V) :
    (double G k).degree v = G.degree v.2 + if G.degree v.2 < k then 1 else 0 := by
  change (doubleNeighbors G k v).length = _
  by_cases h : G.degree v.2 < k
  · rw [doubleNeighbors, if_pos h, if_pos h, List.length_cons, List.length_map]
    rfl
  · rw [doubleNeighbors, if_neg h, if_neg h, List.length_map, Nat.add_zero]
    rfl

def intoDouble {V : Type} (G : Graph V) (k : Nat) : Induced G (double G k) where
  map v := (false, v)
  injective h := congrArg Prod.snd h
  adj u v := by
    simp [Graph.Adj, double, mem_doubleNeighbors]

def Copies (V : Type) : Nat → Type
  | 0 => V
  | n + 1 => Bool × Copies V n

def complete {V : Type} (G : Graph V) (k : Nat) : (n : Nat) → Graph (Copies V n)
  | 0 => G
  | n + 1 => double (complete G k n) k

def intoComplete {V : Type} (G : Graph V) (k : Nat) :
    (n : Nat) → Induced G (complete G k n)
  | 0 => Induced.refl G
  | n + 1 => (intoComplete G k n).comp (intoDouble (complete G k n) k)

theorem complete_bounds {V : Type} (G : Graph V) (k : Nat)
    (h : ∀ v, G.degree v ≤ k) (n : Nat) (hn : n ≤ k) (v : Copies V n) :
    n ≤ (complete G k n).degree v ∧ (complete G k n).degree v ≤ k := by
  induction n with
  | zero => exact ⟨Nat.zero_le _, h v⟩
  | succ n ih =>
    change n + 1 ≤ (double (complete G k n) k).degree v ∧
      (double (complete G k n) k).degree v ≤ k
    rw [degree_double]
    have bounds := ih (by omega) v.2
    split <;> omega

theorem complete_regular {V : Type} (G : Graph V) (k : Nat) (h : ∀ v, G.degree v ≤ k)
    (v : Copies V k) : (complete G k k).degree v = k :=
  Nat.le_antisymm (complete_bounds G k h k (Nat.le_refl k) v).2
    (complete_bounds G k h k (Nat.le_refl k) v).1

/-- Coordinate conditions using a direction vector and open-segment affine parameters.
The reduction applies, in particular, when the coordinate type is the real field. -/
def Parallel {R : Type} [Sub R] [Mul R] (p q d : R × R) : Prop :=
  (q.1 - p.1) * d.2 = (q.2 - p.2) * d.1

def OnOpenSegment {R : Type} [Zero R] [OfNat R 1] [LT R] [Sub R] [Mul R] [Add R]
    (r p q : R × R) : Prop :=
  ∃ t : R, 0 < t ∧ t < 1 ∧
    r.1 = p.1 + t * (q.1 - p.1) ∧ r.2 = p.2 + t * (q.2 - p.2)

/-- Vertices are distinct, edge slopes come from the allowed directions, and
no edge contains a third vertex. Crossings between edges are allowed. -/
structure Drawing {V R : Type} [Zero R] [OfNat R 1] [LT R] [Sub R] [Mul R] [Add R]
    (G : Graph V) (directions : R × R → Prop) where
  point : V → R × R
  injective : ∀ {u v}, point u = point v → u = v
  slopes : ∀ u v, G.Adj u v →
    ∃ d, d ≠ (0, 0) ∧ directions d ∧ Parallel (point u) (point v) d
  clear : ∀ u v w, G.Adj u v → w ≠ u → w ≠ v →
    ¬OnOpenSegment (point w) (point u) (point v)

def Drawing.restrict {V W R : Type} [Zero R] [OfNat R 1] [LT R] [Sub R] [Mul R] [Add R]
    {G : Graph V} {H : Graph W} {directions : R × R → Prop}
    (D : Drawing H directions) (f : Induced G H) : Drawing G directions where
  point := D.point ∘ f.map
  injective h := f.injective (D.injective h)
  slopes u v h := D.slopes (f.map u) (f.map v) ((f.adj u v).mpr h)
  clear u v w h hwu hwv :=
    D.clear (f.map u) (f.map v) (f.map w) ((f.adj u v).mpr h)
      (fun h' => hwu (f.injective h')) (fun h' => hwv (f.injective h'))

/-- For a fixed slope palette, the universal degree-four question is equivalent
to its restriction to four-regular finite simple graphs. -/
theorem fixedPalette_iff_regular {R : Type} [Zero R] [OfNat R 1] [LT R]
    [Sub R] [Mul R] [Add R] (directions : R × R → Prop) :
    (∀ (V : Type) (G : Graph V), (∀ v, G.degree v ≤ 4) → Nonempty (Drawing G directions)) ↔
    (∀ (V : Type) (G : Graph V), (∀ v, G.degree v = 4) → Nonempty (Drawing G directions)) := by
  constructor
  · intro h V G hG
    exact h V G (fun v => Nat.le_of_eq (hG v))
  · intro h V G hG
    obtain ⟨D⟩ := h (Copies V 4) (complete G 4 4) (complete_regular G 4 hG)
    exact ⟨D.restrict (intoComplete G 4 4)⟩

/-- The same reduction holds when each graph is allowed to choose its own
palette, with any fixed bound on its size. -/
theorem boundedSlopes_iff_regular {R : Type} [Zero R] [OfNat R 1] [LT R]
    [Sub R] [Mul R] [Add R] (s : Nat) :
    (∀ (V : Type) (G : Graph V), (∀ v, G.degree v ≤ 4) →
      ∃ palette : List (R × R), palette.length ≤ s ∧
        Nonempty (Drawing G (fun d => d ∈ palette))) ↔
    (∀ (V : Type) (G : Graph V), (∀ v, G.degree v = 4) →
      ∃ palette : List (R × R), palette.length ≤ s ∧
        Nonempty (Drawing G (fun d => d ∈ palette))) := by
  constructor
  · intro h V G hG
    exact h V G (fun v => Nat.le_of_eq (hG v))
  · intro h V G hG
    obtain ⟨palette, hp, ⟨D⟩⟩ := h (Copies V 4) (complete G 4 4) (complete_regular G 4 hG)
    exact ⟨palette, hp, ⟨D.restrict (intoComplete G 4 4)⟩⟩

end DegreeFourSlopes

#print axioms DegreeFourSlopes.fixedPalette_iff_regular
#print axioms DegreeFourSlopes.boundedSlopes_iff_regular
