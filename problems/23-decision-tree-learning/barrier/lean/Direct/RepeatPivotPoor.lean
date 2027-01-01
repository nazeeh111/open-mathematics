import Direct.RepeatPivotSample

/-!
# Summing the estimate over poor prefixes

Vertices are indexed individually. Only vertices asking the same question
must have disjoint prefix cells. We pay for the full directional influence
at most r times, and for each exceptional sample at most once per direction.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Pivot

variable {I J V : Type} [DecidableEq I] {S : Finset I} {i : I} {m : ℕ}
    {G : Finset (Finset I)} {f : Input I → Bool} {x : Input I}

/-- Every listed group misses more than m positions on the path including i. -/
def Poor (G : Finset (Finset I)) (S : Finset I) (i : I) (m : ℕ) : Prop :=
  ∀ U ∈ G, m < (insert i S \ U).card

/-- A group in the list comes from two forcing rows covering this edge. -/
def Listed (G : Finset (Finset I)) (f : Input I → Bool) (i : I) (x : Input I) : Prop :=
  ∃ N P : Finset I, N ∪ P ∈ G ∧
    (∀ y, Agrees N y (endpoint i false x) → f y = false) ∧
    (∀ y, Agrees P y (endpoint i true x) → f y = true)

/-- The terminal bit must be in the group. Thus even after removing the
terminal bit the path misses at least m+1 positions. -/
theorem Listed.witness (h : Listed G f i x) (poor : Poor G S i m) :
    Witness f i S (m+1) x := by
  obtain ⟨N,P,mem,lo,hi⟩ := h
  have pin : i ∈ N := by
    by_contra away
    have same : Agrees N (endpoint i true x) (endpoint i false x) := by
      intro j hj
      have ne : j ≠ i := fun eq => away (eq ▸ hj)
      simp [endpoint,ne]
    have zero := lo _ same
    have one := hi (endpoint i true x) (fun _ _ => rfl)
    simp [one] at zero
  have sub : (insert i S \ (N ∪ P)) ⊆ S \ (N ∪ P) := by
    intro j hj
    obtain ⟨js,ng⟩ := mem_sdiff.mp hj
    rcases mem_insert.mp js with rfl|js
    · exact (ng (mem_union_left _ pin)).elim
    exact mem_sdiff.mpr ⟨js,ng⟩
  exact ⟨N,P,(poor _ mem).trans_le (card_le_card sub),lo,hi⟩

variable [Fintype I] {r D e : ℕ} {U : Finset V} {bit : V → I}
    {path : V → Finset I} {value : V → Input I}

theorem read_sum (read : ∀ i, (U.filter fun v => bit v = i).card ≤ r) (w : I → ℕ) :
    ∑ v ∈ U, w (bit v) ≤ r * ∑ i, w i := by
  rw [← sum_fiberwise' U bit w,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_const_nat (fun _ _ => rfl)]
  exact Nat.mul_le_mul_right _ (read i)

/-- The same exceptional sample cannot reach two occurrences of one bit. -/
theorem charge_sum (Q : J → Input I) (B : I → Finset J)
    (apart : ∀ v ∈ U, ∀ w ∈ U, bit v = bit w → v ≠ w →
      Disjoint (face (path v) (value v)) (face (path w) (value w))) :
    (∑ v ∈ U, (charge Q (B (bit v)) (path v) (value v)).card) ≤ ∑ i ∈ U.image bit, (B i).card := by
  let cost (v : V) := charge Q (B (bit v)) (path v) (value v)
  rw [← sum_fiberwise_of_maps_to (s := U) (t := U.image bit) (g := bit)
    (fun _ hv => mem_image_of_mem _ hv) (fun v => (cost v).card)]
  refine sum_le_sum fun i _ => ?_
  let atBit := U.filter fun v => bit v = i
  have sep : Set.PairwiseDisjoint (↑atBit : Set V) cost := by
    intro v hv w hw ne
    obtain ⟨vu,vi⟩ := mem_filter.mp hv
    obtain ⟨wu,wi⟩ := mem_filter.mp hw
    refine disjoint_left.mpr fun j jv jw => ?_
    have jv' : Q j ∈ face (path v) (value v) :=
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp jv).2⟩
    have jw' : Q j ∈ face (path w) (value w) :=
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp jw).2⟩
    exact disjoint_left.mp (apart v vu w wu (vi.trans wi.symm) ne) jv' jw'
  rw [← card_biUnion sep]
  refine card_le_card fun j hj => ?_
  obtain ⟨v,hv,jv⟩ := mem_biUnion.mp hj
  have vi : bit v = i := (mem_filter.mp hv).2
  exact vi ▸ (mem_filter.mp jv).1

/-- Sum over any finite family of poor vertices of path length at most D.
All counts include multiplicities of the sample indices. -/
theorem poor_sum [Fintype J] {Q : J → Input I} (acc : Accurate Q e)
    (t : UniformBarrier.Tree I) (B : I → Finset J)
    (short : ∀ v ∈ U, (path v).card ≤ D)
    (poor : ∀ v ∈ U, Poor G (path v) (bit v) m)
    (read : ∀ i, (U.filter fun v => bit v = i).card ≤ r)
    (apart : ∀ v ∈ U, ∀ w ∈ U, bit v = bit w → v ≠ w →
      Disjoint (face (path v) (value v)) (face (path w) (value w)))
    (supply : ∀ i j, Q j ∈ pivots t.run i → j ∉ B i → Listed G t.run i (Q j)) :
    (∑ v ∈ U, (face (path v) (value v) ∩ pivots t.run (bit v)).card) *
        Fintype.card J * 2^(m+1) ≤
      r * (∑ i, (pivots t.run i).card) * Fintype.card J +
      U.card * ((2^D + 2^(m+1)) * (t.leaves^2*e)) +
      (∑ i ∈ U.image bit, (B i).card) * Fintype.card (Input I) * 2^(m+1) := by
  have bound (v : V) (hv : v ∈ U) :
      (face (path v) (value v) ∩ pivots t.run (bit v)).card * Fintype.card J * 2^(m+1) ≤
        (pivots t.run (bit v)).card * Fintype.card J +
        (2^D + 2^(m+1)) * (t.leaves^2*e) +
        (charge Q (B (bit v)) (path v) (value v)).card * Fintype.card (Input I) * 2^(m+1) := by
    have step := prefix_pivotal (S := path v) (a := value v) (m := m+1) acc t (bit v)
      (B (bit v)) (fun j hj good =>
        (supply _ j (mem_inter.mp hj).2 good).witness (poor v hv))
    have size := Nat.mul_le_mul_right (t.leaves^2*e)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (short v hv))
    exact (step.trans (Nat.add_le_add (Nat.add_le_add le_rfl size) le_rfl)).trans_eq (by ring)
  have total := sum_le_sum bound
  have fixed (z : ℕ) : (∑ _v ∈ U, z) = U.card * z := sum_const_nat fun _ _ => rfl
  rw [sum_add_distrib,sum_add_distrib,fixed] at total
  simp only [← sum_mul] at total
  exact total.trans (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ (read_sum read (fun i => (pivots t.run i).card))) le_rfl)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (charge_sum Q B apart))))

end Direct.Repetition.Pivot
