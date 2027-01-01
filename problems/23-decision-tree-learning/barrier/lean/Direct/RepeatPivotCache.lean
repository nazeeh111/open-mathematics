import Direct.RepeatPivotPoor

/-!
# Short groups and exceptional samples from a cache of forcing rows

A row of sign b fixes all its positions to b. On a pivotal sample, the
two covering rows intersect exactly at the changed bit. A row longer than
k fixes at least k other positions, so the exceptional cost is paid once
per name and row, independently of the prefix depth.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Pivot

variable {I J V : Type} {f : Input I → Bool} {b : Bool} {T : Finset I} {x : Input I}

/-- A signed forcing row covering a particular word. -/
def Covers (f : Input I → Bool) (b : Bool) (T : Finset I) (x : Input I) : Prop :=
  Agrees T x (fun _ => b) ∧ ∀ y, Agrees T y (fun _ => b) → f y = b

theorem Covers.forces (row : Covers f b T x) : ∀ y, Agrees T y x → f y = b :=
  fun y same => row.2 y fun i hi => (same i hi).trans (row.1 i hi)

variable [DecidableEq I] {k : ℕ} {R : Bool → Finset (Finset I)}

/-- Pair short rows meeting in exactly one position, and include the empty group. -/
def groups (R : Bool → Finset (Finset I)) (k : ℕ) : Finset (Finset I) :=
  insert ∅ ((((R false) ×ˢ (R true)).filter fun p =>
    p.1.card ≤ k ∧ p.2.card ≤ k ∧ (p.1 ∩ p.2).card = 1).image fun p => p.1 ∪ p.2)

theorem group_count (R : Bool → Finset (Finset I)) (k : ℕ) :
    (groups R k).card ≤ (R false).card * (R true).card + 1 := by
  unfold groups
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact card_image_le.trans ((card_filter_le _ _).trans_eq (card_product _ _))

theorem group_size (h : T ∈ groups R k) : T.card ≤ k+k := by
  rcases mem_insert.mp h with rfl|h
  · simp
  obtain ⟨⟨N,P⟩,hp,rfl⟩ := mem_image.mp h
  obtain ⟨_,hn,hp,_⟩ := mem_filter.mp hp
  exact (card_union_le _ _).trans (Nat.add_le_add hn hp)

variable [Fintype I] {i : I}

theorem Covers.terminal (row : Covers f b T (endpoint i b x)) (live : x ∈ pivots f i) :
    i ∈ T := by
  by_contra away
  have same (c : Bool) : f (endpoint i c x) = b := by
    apply row.forces
    intro j hj
    have ne : j ≠ i := fun eq => away (eq ▸ hj)
    simp [endpoint,ne]
  exact (mem_filter.mp live).2 ((same false).trans (same true).symm)

theorem intersection {N P : Finset I} (live : x ∈ pivots f i)
    (lo : Covers f false N (endpoint i false x))
    (hi : Covers f true P (endpoint i true x)) : N ∩ P = {i} := by
  ext j
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨jn,jp⟩
    by_contra ne
    have l : x j = false := by simpa [endpoint,ne] using lo.1 j jn
    have h : x j = true := by simpa [endpoint,ne] using hi.1 j jp
    simp [l] at h
  rintro rfl
  exact ⟨lo.terminal live,hi.terminal live⟩

variable [Fintype J] {Q : J → Input I} {j : J} {e : ℕ}

/-- The only coverage needed is at both endpoints of each sampled pivot. -/
def Cache (Q : J → Input I) (R : Bool → Finset (Finset I)) (f : Input I → Bool) : Prop :=
  ∀ i j, Q j ∈ pivots f i → ∀ b, ∃ T ∈ R b, Covers f b T (endpoint i b (Q j))

def lengthy (Q : J → Input I) (R : Bool → Finset (Finset I)) (k : ℕ) (i : I) (b : Bool) :=
  ((R b).filter fun T => k < T.card).biUnion fun T =>
    univ.filter fun j => Q j ∈ face (T.erase i) (fun _ => b)

def exceptional (Q : J → Input I) (R : Bool → Finset (Finset I)) (k : ℕ) (i : I) :=
  lengthy Q R k i false ∪ lengthy Q R k i true

theorem Covers.short (row : Covers f b T (endpoint i b (Q j))) (mem : T ∈ R b)
    (ok : j ∉ lengthy Q R k i b) : T.card ≤ k := by
  apply Nat.le_of_not_lt
  intro large
  apply ok
  refine mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem,large⟩,
    mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
  intro u hu
  obtain ⟨ne,inside⟩ := mem_erase.mp hu
  simpa [endpoint,ne] using row.1 u inside

theorem Cache.listed (cache : Cache Q R f) (live : Q j ∈ pivots f i)
    (ok : j ∉ exceptional Q R k i) : Listed (groups R k) f i (Q j) := by
  obtain ⟨N,hn,lo⟩ := cache i j live false
  obtain ⟨P,hp,hi⟩ := cache i j live true
  have n := lo.short (k := k) hn (fun h => ok (mem_union_left _ h))
  have p := hi.short (k := k) hp (fun h => ok (mem_union_right _ h))
  refine ⟨N,P,mem_insert_of_mem (mem_image.mpr ⟨(N,P),?_,rfl⟩),lo.forces,hi.forces⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hn,hp⟩,n,p,by simp [intersection live lo hi]⟩

/-- A row longer than k pins at least k bits distinct from i. -/
theorem long_row (acc : Accurate Q e) (i : I) (b : Bool) (large : k < T.card) :
    hits Q (face (T.erase i) (fun _ => b)) * Fintype.card (Input I) * 2^k ≤
      Fintype.card (Input I) * Fintype.card J + e * 2^k := by
  let A := face (T.erase i) (fun _ => b)
  have size : k ≤ (T.erase i).card :=
    le_trans (show k ≤ T.card - 1 by omega) pred_card_le_card_erase
  have tiny := (Nat.mul_le_mul_left A.card
    (Nat.pow_le_pow_right (by decide : 0 < 2) size)).trans
      (pinned_bound A (T.erase i) (fun _ => b) (fun _ hx => (mem_filter.mp hx).2))
  have bound := (acc A _ (face_cell _ _)).1
  calc
    _ ≤ (A.card * Fintype.card J + e) * 2^k := Nat.mul_le_mul_right _ bound
    _ = A.card * 2^k * Fintype.card J + e * 2^k := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ tiny) le_rfl

theorem lengthy_bound (acc : Accurate Q e) (R : Bool → Finset (Finset I))
    (k : ℕ) (i : I) (b : Bool) :
    (lengthy Q R k i b).card * Fintype.card (Input I) * 2^k ≤
      (R b).card * (Fintype.card (Input I) * Fintype.card J + e * 2^k) := by
  let rows := (R b).filter fun T => k < T.card
  let cost := Fintype.card (Input I) * Fintype.card J + e * 2^k
  unfold lengthy
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_biUnion_le)).trans ?_
  rw [sum_mul,sum_mul]
  calc
    _ ≤ ∑ _T ∈ rows, cost := sum_le_sum fun _ h => long_row acc i b (mem_filter.mp h).2
    _ = rows.card * cost := sum_const_nat fun _ _ => rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (card_filter_le _ _)

theorem exceptional_bound (acc : Accurate Q e) (R : Bool → Finset (Finset I))
    (k : ℕ) (names : Finset I) :
    (∑ i ∈ names, (exceptional Q R k i).card) * Fintype.card (Input I) * 2^k ≤
      names.card * (((R false).card + (R true).card) *
        (Fintype.card (Input I) * Fintype.card J + e * 2^k)) := by
  rw [sum_mul,sum_mul,← sum_const_nat (s := names) (f := fun _ =>
    ((R false).card + (R true).card) * (Fintype.card (Input I) * Fintype.card J + e * 2^k))
    (fun _ _ => rfl)]
  refine sum_le_sum fun i _ => ?_
  unfold exceptional
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_union_le _ _))).trans ?_
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (lengthy_bound acc R k i false) (lengthy_bound acc R k i true)

/-- The entire poor-prefix estimate with no unspecified exceptional set.
The right side charges total influence, cylinder discrepancy, and long rows.
All denominators have been cleared. -/
theorem cached_poor_sum (acc : Accurate Q e) (t : UniformBarrier.Tree I)
    (cache : Cache Q R t.run) {U : Finset V} {bit : V → I}
    {path : V → Finset I} {value : V → Input I} {m D r : ℕ}
    (short : ∀ v ∈ U, (path v).card ≤ D)
    (poor : ∀ v ∈ U, Poor (groups R k) (path v) (bit v) m)
    (read : ∀ i, (U.filter fun v => bit v = i).card ≤ r)
    (apart : ∀ v ∈ U, ∀ w ∈ U, bit v = bit w → v ≠ w →
      Disjoint (face (path v) (value v)) (face (path w) (value w))) :
    (∑ v ∈ U, (face (path v) (value v) ∩ pivots t.run (bit v)).card) *
        Fintype.card J * 2^(m+1) * 2^k ≤
      (r * (∑ i, (pivots t.run i).card) * Fintype.card J +
        U.card * ((2^D + 2^(m+1)) * (t.leaves^2*e))) * 2^k +
      (U.image bit).card * (((R false).card + (R true).card) *
        (Fintype.card (Input I) * Fintype.card J + e * 2^k)) * 2^(m+1) := by
  have total := poor_sum acc t (exceptional Q R k) short poor read apart
    (fun _ _ live ok => cache.listed live ok)
  refine (Nat.mul_le_mul_right (2^k) total).trans ?_
  rw [Nat.add_mul,Nat.mul_right_comm _ (2^(m+1)) (2^k)]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (exceptional_bound acc R k _))

end Direct.Repetition.Pivot
