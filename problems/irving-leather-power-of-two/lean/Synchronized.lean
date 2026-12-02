import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.Perm

namespace IrvingLeather.Synchronized

/-- A finite history can be represented by repeating its terminal matching.
Ranks here are zero-based, compressed to the partners actually visited. -/
structure History (M W : Type*) where
  atTime : ℕ → M ≃ W
  rank : M → W → ℕ
  start : ∀ m, rank m (atTime 0 m) = 0
  advance : ∀ t m, atTime (t+1) m ≠ atTime t m →
    rank m (atTime (t+1) m) = rank m (atTime t m) + 1
  column : ∀ i j m n, atTime i m = atTime j n →
    rank m (atTime i m) = rank n (atTime j n) → m = n

namespace History

variable {M W : Type*} (H : History M W)

abbrev r (t : ℕ) (m : M) := H.rank m (H.atTime t m)

def previous (t : ℕ) : M ≃ M := (H.atTime (t+1)).trans (H.atTime t).symm

@[simp] theorem previous_partner (t : ℕ) (m : M) :
    H.atTime t (H.previous t m) = H.atTime (t+1) m := by simp [previous]

theorem rankMono (m : M) : Monotone (fun t => H.r t m) := by
  apply monotone_nat_of_le_succ
  intro t
  by_cases same : H.atTime (t+1) m = H.atTime t m
  · simp [r, same]
  · have h : H.r (t+1) m = H.r t m + 1 := H.advance t m same
    exact (Nat.le_succ _).trans h.ge

/-- Every chronological rank up to the current one has been seen by this woman,
and no higher rank has yet been seen. -/
def WomanPrefix (t : ℕ) : Prop := ∀ m k,
  (∃ i ≤ t, ∃ n, H.atTime i n = H.atTime t m ∧ H.r i n = k) ↔ k ≤ H.r t m

private theorem zeroPrefix : H.WomanPrefix 0 := by
  intro m k
  constructor
  · rintro ⟨i, hi, n, _, hk⟩
    obtain rfl : i = 0 := by omega
    simpa [r, H.start] using le_of_eq hk.symm
  · intro h
    have eq : k = 0 := by simpa [r, H.start] using h
    exact ⟨0, le_rfl, m, rfl, (H.start m).trans eq.symm⟩

/-- Every permutation cycle moves partners from the same old rank. -/
private theorem stepSync [Fintype M] (t : ℕ) (pref : H.WomanPrefix t) :
    ∀ m, H.r t (H.previous t m) = H.r t m := by
  classical
  have le (m : M) : H.r t (H.previous t m) ≤ H.r t m := by
    by_cases same : H.atTime (t+1) m = H.atTime t m
    · have eq := (H.atTime t).injective ((H.previous_partner t m).trans same)
      simp [eq]
    have next : H.r (t+1) m = H.r t m + 1 := H.advance t m same
    by_contra! lt
    have bound : H.r (t+1) m ≤ H.r t (H.previous t m) := by omega
    obtain ⟨i, hi, n, hw, hr⟩ := (pref _ _).mpr bound
    have nm := H.column i (t+1) n m (hw.trans (H.previous_partner t m)) hr
    subst n
    have mon : H.r i m ≤ H.r t m := H.rankMono m hi
    omega
  apply fun m => (Finset.sum_eq_sum_iff_of_le (fun x _ => le x)).mp
    ((H.previous t).sum_comp (H.r t)) m (Finset.mem_univ m)

theorem womanPrefix [Fintype M] (t : ℕ) : H.WomanPrefix t := by
  induction t with
  | zero => exact H.zeroPrefix
  | succ t ih =>
    intro m k
    have sync := H.stepSync t ih m
    have step : H.r (t+1) m ≤ H.r t m + 1 := by
      by_cases same : H.atTime (t+1) m = H.atTime t m
      · simp [r, same]
      · exact (H.advance t m same).le
    constructor
    · rintro ⟨i, hi, n, hw, hr⟩
      by_cases now : i = t+1
      · subst i
        obtain rfl := (H.atTime (t+1)).injective hw
        exact hr.symm.le
      have before : i ≤ t := by omega
      have key := (ih (H.previous t m) k).mp
        ⟨i, before, n, hw.trans (H.previous_partner t m).symm, hr⟩
      exact (key.trans sync.le).trans (H.rankMono m (Nat.le_succ t))
    · intro hk
      by_cases now : k = H.r (t+1) m
      · exact ⟨t+1, le_rfl, m, rfl, now.symm⟩
      have before : k ≤ H.r t (H.previous t m) := by omega
      obtain ⟨i, hi, n, hw, hr⟩ := (ih _ _).mpr before
      exact ⟨i, hi.trans (Nat.le_succ t), n, hw.trans (H.previous_partner t m), hr⟩

theorem synchronized [Fintype M] (t : ℕ) (m : M) :
    H.r t (H.previous t m) = H.r t m := H.stepSync t (H.womanPrefix t) m


theorem manPrefix (t : ℕ) (m : M) (k : ℕ) :
    (∃ i ≤ t, H.r i m = k) ↔ k ≤ H.r t m := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact H.rankMono m hi
  · induction t with
    | zero =>
      intro hk
      have h : H.r 0 m = 0 := H.start m
      exact ⟨0, le_rfl, by omega⟩
    | succ t ih =>
      intro hk
      by_cases eq : H.r (t+1) m = k
      · exact ⟨t+1, le_rfl, eq⟩
      have le : k ≤ H.r t m := by
        by_cases same : H.atTime (t+1) m = H.atTime t m
        · simpa [r, same] using hk
        · have h : H.r (t+1) m = H.r t m + 1 := H.advance t m same
          omega
      obtain ⟨i, hi, hr⟩ := ih le
      exact ⟨i, hi.trans (Nat.le_succ t), hr⟩

noncomputable def menSeen (t : ℕ) (w : W) : Finset M := by
  classical
  exact (Finset.range (t+1)).image (fun i => (H.atTime i).symm w)

noncomputable def womenSeen (t : ℕ) (m : M) : Finset W := by
  classical
  exact (Finset.range (t+1)).image (fun i => H.atTime i m)

private theorem memMen {t : ℕ} {w : W} {m : M} :
    m ∈ H.menSeen t w ↔ ∃ i ≤ t, H.atTime i m = w := by
  classical
  simp only [menSeen, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff, Equiv.symm_apply_eq]
  constructor <;> rintro ⟨i, hi, eq⟩ <;> exact ⟨i, hi, eq.symm⟩

private theorem memWomen {t : ℕ} {w : W} {m : M} :
    w ∈ H.womenSeen t m ↔ ∃ i ≤ t, H.atTime i m = w := by
  classical
  simp [womenSeen, Nat.lt_succ_iff]

/-- The matched partners have equal numbers of distinct partners visited by
each time. Row rank injectivity is needed only on the visited set. -/
theorem degrees [Fintype M] (t : ℕ) (m : M)
    (row : Set.InjOn (H.rank m) (H.womenSeen t m : Set W)) :
    (H.womenSeen t m).card = (H.menSeen t (H.atTime t m)).card := by
  classical
  let w := H.atTime t m
  have left : (H.womenSeen t m).image (H.rank m) = Finset.range (H.r t m + 1) := by
    ext k
    rw [Finset.mem_range, Nat.lt_succ_iff, ← H.manPrefix t m k, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨i, hi, rfl⟩ := H.memWomen.mp hv
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨H.atTime i m, H.memWomen.mpr ⟨i, hi, rfl⟩, rfl⟩
  have right : (H.menSeen t w).image (fun n => H.rank n w) = Finset.range (H.r t m + 1) := by
    ext k
    rw [Finset.mem_range, Nat.lt_succ_iff, ← H.womanPrefix t m k, Finset.mem_image]
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨i, hi, hw⟩ := H.memMen.mp hn
      exact ⟨i, hi, n, hw, congrArg (H.rank n) hw⟩
    · rintro ⟨i, hi, n, hw, rfl⟩
      exact ⟨n, H.memMen.mpr ⟨i, hi, hw⟩, congrArg (H.rank n) hw.symm⟩
  have col : Set.InjOn (fun n => H.rank n w) (H.menSeen t w : Set M) := by
    intro a ha b hb hab
    obtain ⟨i, _, hi⟩ := H.memMen.mp ha
    obtain ⟨j, _, hj⟩ := H.memMen.mp hb
    apply H.column i j a b (hi.trans hj.symm)
    simpa [hi, hj] using hab
  calc
    _ = ((H.womenSeen t m).image (H.rank m)).card := (Finset.card_image_of_injOn row).symm
    _ = ((H.menSeen t w).image (fun n => H.rank n w)).card := congrArg Finset.card (left.trans right.symm)
    _ = _ := Finset.card_image_of_injOn col


/-- A finite balanced directed graph with a strictly increasing potential on
its edges has no edges. Counting the potential over directed edge endpoints
gives equal sums, even though each edge would increase it. -/
private theorem noArcs {A : Type*} [Fintype A] (arc : A → A → Prop) [DecidableRel arc]
    (balance : ∀ i, (Finset.univ.filter (arc i)).card =
      (Finset.univ.filter (fun j => arc j i)).card)
    (potential : A → ℕ) (rises : ∀ i j, arc i j → potential i < potential j) :
    ∀ i j, ¬arc i j := by
  classical
  let a := fun i j => if arc i j then potential i else 0
  let b := fun i j => if arc i j then potential j else 0
  have le (i j) : a i j ≤ b i j := by
    by_cases h : arc i j
    · simpa [a, b, h] using (rises i j h).le
    · simp [a, b, h]
  have sumEq : (∑ i, ∑ j, a i j) = ∑ i, ∑ j, b i j := by
    calc
      _ = ∑ i, (Finset.univ.filter (arc i)).card * potential i := by
        simp [a, ← Finset.sum_filter]
      _ = ∑ i, (Finset.univ.filter (fun j => arc j i)).card * potential i := by
        simp_rw [balance]
      _ = ∑ j, ∑ i, b i j := by simp [b, ← Finset.sum_filter]
      _ = _ := Finset.sum_comm
  have rows (i : A) := (Finset.sum_eq_sum_iff_of_le
    (fun i _ => Finset.sum_le_sum (fun j _ => le i j))).mp sumEq i (Finset.mem_univ i)
  intro i j h
  have eq := (Finset.sum_eq_sum_iff_of_le (fun k _ => le i k)).mp (rows i) j (Finset.mem_univ j)
  exact (rises i j h).ne (by simpa [a, b, h] using eq)

/-- If never-visited pairs at the endpoint point strictly forward in a
topological order, rank synchronization forces every pair to have been visited. -/
theorem saturated [Fintype M] (t : ℕ)
    (row : ∀ m, Set.InjOn (H.rank m) (H.womenSeen t m : Set W))
    (potential : M → ℕ) (forward : ∀ i j, H.atTime t j ∉ H.womenSeen t i →
      potential i < potential j) : ∀ i w, w ∈ H.womenSeen t i := by
  classical
  let arc := fun i j => H.atTime t j ∉ H.womenSeen t i
  have out (m : M) : Finset.univ.filter (arc m) =
      ((H.womenSeen t m).map (H.atTime t).symm.toEmbedding)ᶜ := by
    ext j
    simp [arc, Finset.mem_map, Equiv.symm_apply_eq]
  have incoming (m : M) : Finset.univ.filter (fun j => arc j m) =
      (H.menSeen t (H.atTime t m))ᶜ := by
    ext j
    simp [arc, H.memWomen, H.memMen]
  have balance (m : M) : (Finset.univ.filter (arc m)).card =
      (Finset.univ.filter (fun j => arc j m)).card := by
    rw [out, incoming, Finset.card_compl, Finset.card_compl, Finset.card_map, H.degrees t m (row m)]
  have empty := noArcs arc balance potential forward
  intro i w
  obtain ⟨j, rfl⟩ := (H.atTime t).surjective w
  exact Classical.byContradiction (empty i j)

end History

#print axioms History.womanPrefix
#print axioms History.synchronized
#print axioms History.degrees
#print axioms History.saturated

end IrvingLeather.Synchronized
