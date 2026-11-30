import Std

namespace ForestColor

/-- Vertices are numbered in insertion order. -/
def Earlier (adj : Nat → Nat → Prop) (v u : Nat) : Prop :=
  u < v ∧ adj v u

/-- A color is admissible at a vertex if at most one earlier neighbor has it. -/
def Admissible (adj : Nat → Nat → Prop) (color : Nat → Bool)
    (v : Nat) (shade : Bool) : Prop :=
  ∀ a b, Earlier adj v a → Earlier adj v b →
    color a = shade → color b = shade → a = b

/-- The formulation only counts distinct earlier neighbors. -/
def AtMostThreeEarlier (adj : Nat → Nat → Prop) (v : Nat) : Prop :=
  ∀ a b c d, Earlier adj v a → Earlier adj v b →
    Earlier adj v c → Earlier adj v d →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False

theorem admissible_exists {adj : Nat → Nat → Prop} {v : Nat}
    (degree : AtMostThreeEarlier adj v) (color : Nat → Bool) :
    ∃ shade, Admissible adj color v shade := by
  classical
  apply Classical.byContradiction
  intro h
  have bad (shade : Bool) : ¬ Admissible adj color v shade :=
    fun good => h ⟨shade, good⟩
  have badFalse := bad false
  have badTrue := bad true
  simp only [Admissible, Classical.not_forall, not_imp] at badFalse badTrue
  obtain ⟨a, b, ha, hb, ca, cb, hab⟩ := badFalse
  obtain ⟨c, d, hc, hd, cc, cd, hcd⟩ := badTrue
  have distinct {x y : Nat} (hx : color x = false) (hy : color y = true) : x ≠ y := by
    intro e
    subst y
    exact Bool.noConfusion (hx.symm.trans hy)
  exact degree a b c d ha hb hc hd hab
    (distinct ca cc) (distinct ca cd) (distinct cb cc) (distinct cb cd) hcd

/-- Extend the specified prefix to the first `extra` added vertices. -/
theorem greedy_extension (adj : Nat → Nat → Prop) (cut extra : Nat)
    (precolor : Nat → Bool)
    (degree : ∀ v, cut ≤ v → v < cut + extra → AtMostThreeEarlier adj v) :
    ∃ color : Nat → Bool, (∀ v, v < cut → color v = precolor v) ∧
      (∀ v, cut ≤ v → v < cut + extra → Admissible adj color v (color v)) := by
  induction extra with
  | zero =>
    exact ⟨precolor, fun _ _ => rfl, fun _ _ _ => by omega⟩
  | succ extra ih =>
    let next := cut + extra
    obtain ⟨old, preserve, good⟩ := ih (fun v lo hi => degree v lo (by omega))
    obtain ⟨shade, canUse⟩ := admissible_exists (degree next (by dsimp [next]; omega)
      (by dsimp [next]; omega)) old
    let color (v : Nat) := if v = next then shade else old v
    have unchanged {v : Nat} (lt : v < next) : color v = old v :=
      if_neg (by omega)
    have chosen : color next = shade := if_pos rfl
    refine ⟨color, fun v lt => (unchanged (by dsimp [next]; omega)).trans (preserve v lt), ?_⟩
    intro v lo hi a b ha hb ca cb
    have ha' := ha.1
    have hb' := hb.1
    have vle : v ≤ next := by dsimp [next]; omega
    rw [unchanged (by omega)] at ca cb
    by_cases same : v = next
    · subst v
      rw [chosen] at ca cb
      exact canUse a b ha hb ca cb
    · rw [unchanged (by omega)] at ca cb
      exact good v lo (by omega) a b ha hb ca cb

/-- A finite nonempty monochromatic vertex set with minimum internal degree two.
    The vertex list may contain repetitions. -/
def MonochromaticCore (adj : Nat → Nat → Prop) (color : Nat → Bool)
    (vertices : List Nat) : Prop :=
  vertices ≠ [] ∧ ∃ shade, (∀ v ∈ vertices, color v = shade) ∧
    ∀ v ∈ vertices, ∃ a ∈ vertices, ∃ b ∈ vertices,
      a ≠ b ∧ a ≠ v ∧ b ≠ v ∧ adj v a ∧ adj v b

private theorem list_has_greatest {vertices : List Nat} (nonempty : vertices ≠ []) :
    ∃ v ∈ vertices, ∀ u ∈ vertices, u ≤ v := by
  induction vertices with
  | nil => contradiction
  | cons head tail ih =>
    by_cases empty : tail = []
    · subst tail
      exact ⟨head, by simp, by simp⟩
    · obtain ⟨top, member, greatest⟩ := ih empty
      by_cases le : head ≤ top
      · refine ⟨top, List.mem_cons_of_mem _ member, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact le
        · exact greatest u hu
      · refine ⟨head, by simp, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact Nat.le_refl _
        · exact Nat.le_trans (greatest u hu) (by omega)

/-- Any monochromatic core after the extension lies wholly in the original prefix. -/
theorem core_stays_in_prefix {adj : Nat → Nat → Prop} {color : Nat → Bool}
    {cut total : Nat}
    (good : ∀ v, cut ≤ v → v < total → Admissible adj color v (color v))
    {vertices : List Nat} (bounded : ∀ v ∈ vertices, v < total)
    (core : MonochromaticCore adj color vertices) :
    ∀ v ∈ vertices, v < cut := by
  obtain ⟨nonempty, shade, mono, neighbors⟩ := core
  obtain ⟨top, member, greatest⟩ := list_has_greatest nonempty
  have top_lt : top < cut := by
    apply Classical.byContradiction
    intro h
    obtain ⟨a, ha, b, hb, distinct, antop, bntop, ea, eb⟩ := neighbors top member
    have ale := greatest a ha
    have ble := greatest b hb
    exact distinct (good top (by omega) (bounded top member) a b
      ⟨by omega, ea⟩ ⟨by omega, eb⟩
      ((mono a ha).trans (mono top member).symm)
      ((mono b hb).trans (mono top member).symm))
  intro v hv
  exact Nat.lt_of_le_of_lt (greatest v hv) top_lt

/-- On a finite simple undirected graph this is the forest condition on both
    color classes, expressed as the absence of a nonempty internal 2-core. -/
def ForestColoring (adj : Nat → Nat → Prop) (color : Nat → Bool)
    (total : Nat) : Prop :=
  ∀ vertices, (∀ v ∈ vertices, v < total) → ¬ MonochromaticCore adj color vertices

theorem forest_coloring_extends (adj : Nat → Nat → Prop) (cut extra : Nat)
    (precolor : Nat → Bool) (forest : ForestColoring adj precolor cut)
    (degree : ∀ v, cut ≤ v → v < cut + extra → AtMostThreeEarlier adj v) :
    ∃ color : Nat → Bool, (∀ v, v < cut → color v = precolor v) ∧
      ForestColoring adj color (cut + extra) := by
  obtain ⟨color, preserve, good⟩ := greedy_extension adj cut extra precolor degree
  refine ⟨color, preserve, ?_⟩
  intro vertices bounded core
  have inPrefix := core_stays_in_prefix good bounded core
  obtain ⟨nonempty, shade, mono, neighbors⟩ := core
  exact forest vertices inPrefix
    ⟨nonempty, shade, fun v hv => (preserve v (inPrefix v hv)).symm.trans (mono v hv),
      neighbors⟩

/-- The usual cyclic encoding of a simple cycle, with indices taken modulo its length. -/
def IsSimpleCycle (adj : Nat → Nat → Prop) {length : Nat}
    (vertices : Fin length → Nat) : Prop :=
  3 ≤ length ∧ (∀ i j, vertices i = vertices j → i = j) ∧
  ∀ i, adj (vertices i) (vertices ⟨(i.val + 1) % length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

theorem simple_cycle_is_core {adj : Nat → Nat → Prop}
    (symmetric : ∀ a b, adj a b → adj b a) {length : Nat}
    {vertices : Fin length → Nat} (cycle : IsSimpleCycle adj vertices)
    {color : Nat → Bool} {shade : Bool} (mono : ∀ i, color (vertices i) = shade) :
    MonochromaticCore adj color (List.ofFn vertices) := by
  obtain ⟨atLeastThree, injective, edge⟩ := cycle
  refine ⟨?_, shade, ?_, ?_⟩
  · apply List.length_pos_iff.mp
    rw [List.length_ofFn]
    omega
  · intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact mono i
  · intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    let prev : Fin length := ⟨if i.val = 0 then length - 1 else i.val - 1, by
      split <;> omega⟩
    let next : Fin length := ⟨(i.val + 1) % length, Nat.mod_lt _ (by omega)⟩
    have nextVals : next.val = if i.val + 1 < length then i.val + 1 else 0 := by
      dsimp [next]
      split
      · exact Nat.mod_eq_of_lt (by assumption)
      · have eq : i.val + 1 = length := by omega
        rw [eq, Nat.mod_self]
    have prevStep : (⟨(prev.val + 1) % length, Nat.mod_lt _ (by omega)⟩ : Fin length) = i := by
      apply Fin.ext
      change (prev.val + 1) % length = i.val
      dsimp [prev]
      split
      · have eq : length - 1 + 1 = length := by omega
        rw [eq, Nat.mod_self]
        omega
      · have eq : i.val - 1 + 1 = i.val := by omega
        rw [eq, Nat.mod_eq_of_lt i.isLt]
    have prevEdge := edge prev
    rw [prevStep] at prevEdge
    refine ⟨vertices prev, List.mem_ofFn.mpr ⟨prev, rfl⟩,
      vertices next, List.mem_ofFn.mpr ⟨next, rfl⟩, ?_, ?_, ?_,
      symmetric _ _ prevEdge, edge i⟩
    · intro eq
      have eqVal := congrArg Fin.val (injective _ _ eq)
      rw [nextVals] at eqVal
      dsimp [prev] at eqVal
      split at eqVal <;> split at eqVal <;> omega
    · intro eq
      have eqVal := congrArg Fin.val (injective _ _ eq)
      dsimp [prev] at eqVal
      split at eqVal <;> omega
    · intro eq
      have eqVal := congrArg Fin.val (injective _ _ eq)
      rw [nextVals] at eqVal
      split at eqVal <;> omega

theorem no_monochromatic_cycle {adj : Nat → Nat → Prop}
    (symmetric : ∀ a b, adj a b → adj b a) {color : Nat → Bool} {total : Nat}
    (forest : ForestColoring adj color total) {length : Nat}
    {vertices : Fin length → Nat} (cycle : IsSimpleCycle adj vertices)
    (bounded : ∀ i, vertices i < total) (shade : Bool) :
    ¬ (∀ i, color (vertices i) = shade) := by
  intro mono
  apply forest (List.ofFn vertices) _ (simple_cycle_is_core symmetric cycle mono)
  intro v hv
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
  exact bounded i

/-- Acyclicity in both color classes, stated directly in terms of simple cycles. -/
def CycleFreeColoring (adj : Nat → Nat → Prop) (color : Nat → Bool)
    (total : Nat) : Prop :=
  ∀ {length : Nat} (vertices : Fin length → Nat), IsSimpleCycle adj vertices →
    (∀ i, vertices i < total) → ∀ shade, ¬ (∀ i, color (vertices i) = shade)

private theorem cycle_free_of_admissible_extension {adj : Nat → Nat → Prop}
    (symmetric : ∀ a b, adj a b → adj b a) {cut total : Nat}
    {precolor color : Nat → Bool} (forest : CycleFreeColoring adj precolor cut)
    (preserve : ∀ v, v < cut → color v = precolor v)
    (good : ∀ v, cut ≤ v → v < total → Admissible adj color v (color v)) :
    CycleFreeColoring adj color total := by
  intro length vertices cycle bounded shade mono
  have core := simple_cycle_is_core symmetric cycle mono
  have inPrefix := core_stays_in_prefix good (fun v hv => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact bounded i) core
  have allInPrefix (i : Fin length) : vertices i < cut :=
    inPrefix _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact forest vertices cycle allInPrefix shade
    (fun i => (preserve _ (allInPrefix i)).symm.trans (mono i))

/-- Any forest coloring of the prefix extends when each new vertex has at most
    three earlier neighbors. The hypothesis and conclusion use simple cycles. -/
theorem cycle_free_coloring_extends {adj : Nat → Nat → Prop}
    (symmetric : ∀ a b, adj a b → adj b a) (cut extra : Nat)
    (precolor : Nat → Bool) (forest : CycleFreeColoring adj precolor cut)
    (degree : ∀ v, cut ≤ v → v < cut + extra → AtMostThreeEarlier adj v) :
    ∃ color : Nat → Bool, (∀ v, v < cut → color v = precolor v) ∧
      CycleFreeColoring adj color (cut + extra) := by
  obtain ⟨color, preserve, good⟩ := greedy_extension adj cut extra precolor degree
  exact ⟨color, preserve, cycle_free_of_admissible_extension symmetric forest preserve good⟩

/-- Give the first added vertex any prescribed admissible shade, then extend over
    `extra` further vertices with at most three earlier neighbors each. -/
theorem cycle_free_coloring_extends_with_shade {adj : Nat → Nat → Prop}
    (symmetric : ∀ a b, adj a b → adj b a) (cut extra : Nat)
    (precolor : Nat → Bool) (forest : CycleFreeColoring adj precolor cut)
    (shade : Bool) (admissible : Admissible adj precolor cut shade)
    (degree : ∀ v, cut + 1 ≤ v → v < cut + 1 + extra → AtMostThreeEarlier adj v) :
    ∃ color : Nat → Bool, (∀ v, v < cut → color v = precolor v) ∧
      color cut = shade ∧ CycleFreeColoring adj color (cut + 1 + extra) := by
  let assigned (v : Nat) := if v = cut then shade else precolor v
  obtain ⟨color, preserve, good⟩ := greedy_extension adj (cut + 1) extra assigned degree
  have preservePrefix (v : Nat) (hv : v < cut) : color v = precolor v :=
    (preserve v (by omega)).trans (if_neg (Nat.ne_of_lt hv))
  have chosen : color cut = shade := (preserve cut (by omega)).trans (if_pos rfl)
  refine ⟨color, preservePrefix, chosen, cycle_free_of_admissible_extension symmetric forest preservePrefix ?_⟩
  intro v lo hi
  by_cases special : v = cut
  · subst v
    intro a b ha hb ca cb
    exact admissible a b ha hb ((preservePrefix a ha.1).symm.trans (ca.trans chosen))
      ((preservePrefix b hb.1).symm.trans (cb.trans chosen))
  · exact good v (by omega) hi

end ForestColor
