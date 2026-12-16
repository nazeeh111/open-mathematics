import Barrier.Lists

open Finset
open scoped BigOperators

namespace UniformBarrier

/-- Choose a single row table and one canonical word for each color. -/
theorem code_and_base (b : ℕ) :
    ∃ (χ : Input (Block b) → Color b) (base : Color b → Input (Block b)),
      (∀ S : Finset (Block b), S.card ≤ b →
        ∀ x : Input (Block b), ∀ c : Color b, ∃ y, Agrees S y x ∧ χ y = c) ∧
      ∀ c, χ (base c) = c := by
  obtain ⟨χ, he⟩ := row_table b
  have existsBase : ∀ c, ∃ y, χ y = c := fun c =>
    (he ∅ (by simp) (fun _ => false) c).imp (fun _ h => h.2)
  choose base hb using existsBase
  exact ⟨χ, base, he, hb⟩

variable {R J : Type} [DecidableEq R] [Fintype J]


theorem assign_colors (a : J → Finset R) {d b l : ℕ} (pl : 0 < l)
    (deg : ∀ r, (univ.filter fun j => r ∈ a j).card ≤ d) (room : d ≤ 2^b*l) :
    ∃ c : J → R → Color b, ∀ s, (contents a c s).card ≤ l := by
  letI : NeZero l := ⟨pl.ne'⟩
  letI : Nonempty (Color b) := ⟨⟨0, Nat.pow_pos (by decide)⟩⟩
  let S (r : R) := univ.filter fun j => r ∈ a j
  have aux : ∀ r, ∃ f : J → Color b × Fin l, Set.InjOn f ↑(S r) := by
    intro r
    obtain ⟨f, _, hf⟩ := reserve (S r) (fun _ => (univ : Finset (Color b × Fin l)))
      (fun _ _ => by simpa [Color, S] using (deg r).trans room)
    exact ⟨f,hf⟩
  choose f hf using aux
  let c := fun j r => (f r j).1
  refine ⟨c, ?_⟩
  intro s
  refine le_trans (card_le_card_of_injOn (fun j => (f s.1 j).2) (t := univ)
    (fun _ _ => mem_univ _) ?_) (by simp)
  intro j hj k hk eq
  obtain ⟨hr,hc⟩ := (mem_filter.mp hj).2
  obtain ⟨hr',hc'⟩ := (mem_filter.mp hk).2
  exact hf s.1 (mem_filter.mpr ⟨mem_univ _, hr⟩) (mem_filter.mpr ⟨mem_univ _, hr'⟩)
    (Prod.ext (hc.trans hc'.symm) eq)

namespace Layout

variable {V : Type} [Fintype V] [LinearOrder V] [DecidableEq J]
  {p : ℕ} (B : ℕ) (L : V → Finset J) (cluster : V → Fin p)

/-- Full product coordinates keep the input type simple. Only comparisons
between distinct slots in a common cluster are queried. -/
abbrev Aux (J V : Type) (B : ℕ) := (J × Fin B) ⊕ (V × V)

def duel (J : Type) (s t : V) : Aux J V B := Sum.inr (min s t, max s t)

def guard (V : Type) (j : J) (i : Fin B) : Aux J V B := Sum.inl (j, i)

def owners (j : J) : Finset V := univ.filter fun s => j ∈ L s

def against (j : J) (s : V) : Finset (Aux J V B) :=
  (univ.filter fun t => cluster t = cluster s ∧ j ∉ L t).image (duel B J s)

def wires (j : J) : Finset (Aux J V B) :=
  (univ.image (guard B V j)) ∪ (owners L j).biUnion (against B L cluster j)

def want (j : J) : Aux J V B → Bool
  | .inl _ => true
  | .inr z => decide (j ∈ L z.2)

omit [Fintype J] in
theorem wire_lower (j : J) : B ≤ (wires B L cluster j).card := by
  have inj : Function.Injective (guard B V j) := fun i l h =>
    congrArg Prod.snd (Sum.inl.inj h)
  unfold wires
  refine le_trans ?_ (card_le_card subset_union_left)
  simp [card_image_of_injective _ inj]

omit [Fintype J] in
theorem wire_upper
    (cap : ∀ i, (univ.filter fun j => cluster j = i).card ≤ B) (j : J) :
    (wires B L cluster j).card ≤ B + (owners L j).card * B := by
  unfold wires
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact card_image_le.trans (by simp)
  have single : ∀ s ∈ owners L j, (against B L cluster j s).card ≤ B := by
    intro s _
    refine card_image_le.trans ((card_le_card ?_).trans (cap (cluster s)))
    exact fun t ht => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.1⟩
  exact card_biUnion_le.trans (by
    simpa using sum_le_card_nsmul (owners L j) (fun s => (against B L cluster j s).card) B single)

theorem wire_load {l : ℕ} (pl : 0 < l) (limit : ∀ s, (L s).card ≤ l)
    (e : Aux J V B) : (univ.filter fun j => e ∈ wires B L cluster j).card ≤ 2*l := by
  let joins : Aux J V B → Finset J := Sum.elim (fun z => {z.1}) (fun z => L z.1 ∪ L z.2)
  have lim : (joins e).card ≤ 2*l := by
    cases e with
    | inl z => exact (card_singleton z.1).le.trans (by omega)
    | inr z => simpa only [joins, Sum.elim_inr, two_mul] using
        (card_union_le _ _).trans (Nat.add_le_add (limit z.1) (limit z.2))
  refine le_trans (card_le_card ?_) lim
  intro j hj
  rcases mem_union.mp (mem_filter.mp hj).2 with hg | hp
  · exact (mem_image.mp hg).elim (fun i hi => by simp [← hi.2, guard, joins])
  obtain ⟨s,hs,h⟩ := mem_biUnion.mp hp
  obtain ⟨t, _, rfl⟩ := mem_image.mp h
  have mem : j ∈ L s := (mem_filter.mp hs).2
  rcases le_total s t with he | he
  · simp [joins, duel, min_eq_left he, mem]
  simp [joins, duel, max_eq_left he, mem]

omit [Fintype J] in
theorem contest {s t : V} (hne : s ≠ t) (hc : cluster s = cluster t) :
    ∃ (e : Aux J V B) (v : Bool),
      (∀ j ∈ L s, j ∉ L t → e ∈ wires B L cluster j ∧ want B L j e ≠ v) ∧
      (∀ j ∈ L t, j ∉ L s → e ∈ wires B L cluster j ∧ want B L j e ≠ !v) := by
  refine ⟨duel B J s t, decide (s < t), ?_, ?_⟩
  · intro j hj hn
    refine ⟨mem_union_right _ (mem_biUnion.mpr
      ⟨s, mem_filter.mpr ⟨mem_univ _, hj⟩, mem_image_of_mem _
        (mem_filter.mpr ⟨mem_univ _, hc.symm, hn⟩)⟩), ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · simp [duel, want, max_eq_right h.le, hn, h]
    simp [duel, want, max_eq_left h.le, hj, not_lt_of_ge h.le, h.le]
  intro j hj hn
  refine ⟨mem_union_right _ (mem_biUnion.mpr
    ⟨t, mem_filter.mpr ⟨mem_univ _, hj⟩, mem_image.mpr
      ⟨s, mem_filter.mpr ⟨mem_univ _, hc, hn⟩, by simp [duel, min_comm, max_comm]⟩⟩), ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · simp [duel, want, max_eq_right h.le, hj, h]
  simp [duel, want, max_eq_left h.le, hn, not_lt_of_ge h.le, h.le]

omit [LinearOrder V] in
theorem clusters (capacity : Fintype.card V ≤ p * B) :
    ∃ cluster : V → Fin p, ∀ i, (univ.filter fun j => cluster j = i).card ≤ B := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin p × Fin B) by simpa using capacity)
  refine ⟨fun j => (g j).1, fun i => ?_⟩
  let S := univ.filter fun j => (g j).1 = i
  have inj : Set.InjOn (fun j => (g j).2) ↑S := fun _ hj _ hl e =>
    g.injective (Prod.ext ((mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm) e)
  change S.card ≤ B
  rw [← card_image_of_injOn inj]
  exact card_le_univ _ |>.trans (by simp)

/- No linear ordering of the slot type is part of the input. -/
omit [LinearOrder V] in
theorem place {l : ℕ} (pl : 0 < l) (limit : ∀ s, (L s).card ≤ l)
    (capacity : Fintype.card V ≤ p * B) :
    ∃ (cls : V → Fin p) (units : J → Finset (Aux J V B)) (val : J → Aux J V B → Bool),
      (∀ j, B ≤ (units j).card) ∧
      (∀ j, (units j).card ≤ B + (owners L j).card * B) ∧
      (∀ e, ∃ S : Finset J, S.card ≤ 2*l ∧ ∀ j, e ∈ units j → j ∈ S) ∧
      ∀ s t, s ≠ t → cls s = cls t → ∃ e v,
        (∀ j ∈ L s, j ∉ L t → e ∈ units j ∧ val j e ≠ v) ∧
        (∀ j ∈ L t, j ∉ L s → e ∈ units j ∧ val j e ≠ !v) := by
  let g := Fintype.equivFin V
  letI : LinearOrder V := LinearOrder.lift' g g.injective
  obtain ⟨cl, cap⟩ := clusters B capacity
  exact ⟨cl, wires B L cl, want B L, wire_lower B L cl, wire_upper B L cl cap,
    fun e => ⟨_, wire_load B L cl pl limit e,
      fun _ he => mem_filter.mpr ⟨mem_univ _, he⟩⟩, fun _ _ => contest B L cl⟩

end Layout

theorem owners_bound [DecidableEq J] [Fintype R] {b : ℕ} (a : J → Finset R)
    (col : J → R → Color b) (j : J) :
    (Layout.owners (contents a col) j).card ≤ (a j).card := by
  apply card_le_card_of_injOn Prod.fst
  · exact fun s hs => (mem_filter.mp (mem_filter.mp hs).2).2.1
  intro s hs t ht eq
  have cs : col j s.1 = s.2 := (mem_filter.mp (mem_filter.mp hs).2).2.2
  have ct : col j t.1 = t.2 := (mem_filter.mp (mem_filter.mp ht).2).2.2
  exact Prod.ext eq (cs.symm.trans ((congrArg (col j) eq).trans ct))

/-- A single public Boolean function works for both implications.
Neither a cover nor a small-value proof is used to choose it. -/
theorem realization [Fintype R] [DecidableEq J] (a : J → Finset R)
    {b B p k K w W d m D h l : ℕ}
    (capacity : Fintype.card R * 2^b ≤ p*B) (rare : 2 * Fintype.card J ≤ 2^B)
    (deg : ∀ r, (univ.filter fun j => r ∈ a j).card ≤ d)
    (pl : 0 < l) (room : d ≤ 2^b*l) (rows : ∀ j, (a j).card ≤ w)
    (width : (8*b+B)*w+B ≤ W) (pos : 0 < b)
    (mark : D ≤ K*b) (mp : 0 < m) (cost : 8*D*l ≤ m) (allow : 4*D*d ≤ m*h) :
    ∃ f : Input (Wire R (Layout.Aux J (Slot R b) B) b) → Bool,
      (∀ U : Finset R, U.card ≤ k → (∀ j, ∃ r ∈ U, r ∈ a j) →
        Builds (fun x => f x = true) (2^(8*b*k+k) * (1+W*(1+w*2^(8*b))^h)^(p*l))) ∧
      (Gap a K m → ∀ t : Tree (Wire R (Layout.Aux J (Slot R b) B) b), 4 * t.leaves ≤ 2^D →
        Fintype.card (Input (Wire R (Layout.Aux J (Slot R b) B) b)) ≤
          4 * (univ.filter fun x => (t.run x != f x) = true).card * 2^W) := by
  obtain ⟨χ, base, extend, normal⟩ := code_and_base b
  obtain ⟨col, limit⟩ := assign_colors a pl deg room
  have cap : Fintype.card (Slot R b) ≤ p*B := by simpa [Slot, Color] using capacity
  obtain ⟨cluster, units, val, hl, hu, load, play⟩ :=
    Layout.place B (contents a col) pl limit cap
  let G : System R J (Layout.Aux J (Slot R b) B) b := ⟨a, col, units, val⟩
  have bound : ∀ j, (G.members j).card * (8*b) + (G.aux j).card ≤ W := by
    intro j
    change (a j).card * (8*b) + (units j).card ≤ W
    have little := (owners_bound a col j).trans (rows j)
    linarith only [width, hu j, Nat.mul_le_mul_right B little,
      Nat.mul_le_mul_right (8*b) (rows j)]
  refine ⟨G.oracle χ base h, ?_, ?_⟩
  · intro U hU cover
    have yes := G.upper χ base (h := h) cluster play limit rows bound U hU cover
    simpa only [Fintype.card_fin] using yes
  intro gap
  have load' : ∀ e, (univ.filter fun j => e ∈ G.aux j).card ≤ 2*l := by
    intro e
    obtain ⟨S,hs,sub⟩ := load e
    exact (card_le_card (fun j hj => sub j (mem_filter.mp hj).2)).trans hs
  exact G.lower χ base gap deg load' bound hl rare pos mark mp
    (by linarith only [cost]) allow extend normal

end UniformBarrier
