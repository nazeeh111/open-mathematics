import Completion

/-!
# Assigning packets of ranks to classes

The number of copies of each class on the right is the number of
symbol columns in that class. Integer counts on each row prescribe
how many packets of a given type to use. When the class totals match,
the assignment is a list of permutations with the required counts.
-/

namespace Balance.Groups
open Finset
variable {n d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def size (c : Fin n → ι) (j : ι) : ℕ := #{u | c u = j}

omit [Fintype ι] in
lemma for_perm (c : Fin n → ι) (e : Equiv.Perm (Fin n)) (j : ι) :
    (∑ i, if c (e i) = j then (1:ℕ) else 0) = size c j := by
  rw [Equiv.sum_comp e (fun u => if c u = j then (1:ℕ) else 0), sum_boole]
  rfl

lemma one_packet (c : Fin n → ι) (x : Fin n → ι → ℕ) (hd : 0 < d)
    (hr : ∀ i, ∑ j, x i j = d)
    (hc : ∀ j, ∑ i, x i j = d * size c j) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, 0 < x i (c (e i)) := by
  let t (i : Fin n) := univ.filter fun u => 0 < x i (c u)
  have hall (s : Finset (Fin n)) : #s ≤ #(s.biUnion t) := by
    let a : Finset ι := univ.filter fun j => ∃ i ∈ s, 0 < x i j
    have hrow (i) (hi : i ∈ s) : ∑ j ∈ a, x i j = d := by
      rw [← hr i]
      refine sum_subset (subset_univ _) ?_
      intro j _ hj
      exact Nat.eq_zero_of_not_pos (fun h => hj (mem_filter.mpr ⟨mem_univ _,i,hi,h⟩))
    have total : ∑ j ∈ a, size c j = #(s.biUnion t) := by
      have hp (j) : size c j = ∑ u, if c u = j then (1:ℕ) else 0 :=
        (for_perm c (Equiv.refl _) j).symm
      simp_rw [hp]
      rw [sum_comm]
      have e (u : Fin n) : c u ∈ a ↔ u ∈ s.biUnion t := by
        simp [a,t]
      simp only [sum_ite_eq, sum_ite_eq',e,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      d * #s = ∑ i ∈ s, ∑ j ∈ a, x i j := by
        rw [sum_congr rfl hrow]
        simp [mul_comm]
      _ = ∑ j ∈ a, ∑ i ∈ s, x i j := sum_comm
      _ ≤ ∑ j ∈ a, ∑ i, x i j := sum_le_sum fun _ _ =>
        sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = d * #(s.biUnion t) := by simp_rw [hc]; rw [← mul_sum,total]
  obtain ⟨f,hf,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    fun i => (mem_filter.mp (h i)).2⟩

theorem allocate (c : Fin n → ι) (x : Fin n → ι → ℕ)
    (hr : ∀ i, ∑ j, x i j = d)
    (hc : ∀ j, ∑ i, x i j = d * size c j) :
    ∃ a : Fin d → Equiv.Perm (Fin n),
      ∀ i j, ∑ k, (if c (a k i) = j then (1:ℕ) else 0) = x i j := by
  induction d generalizing x with
  | zero =>
    refine ⟨Fin.elim0, fun i j => ?_⟩
    have : x i j ≤ ∑ u, x i u := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [hr] at this
    simp [Nat.eq_zero_of_le_zero this]
  | succ d ih =>
    obtain ⟨e,he⟩ := one_packet c x (by omega : 0 < d+1) hr hc
    let z (i : Fin n) (j : ι) := x i j - if c (e i) = j then 1 else 0
    have h (i j) : z i j + (if c (e i) = j then 1 else 0) = x i j := by
      unfold z
      split
      · next h => subst j; have := he i; omega
      · omega
    have r (i) : ∑ j, z i j = d := by
      have h1 := sum_congr (rfl : (univ : Finset ι) = univ) (fun j _ => h i j)
      rw [sum_add_distrib,hr] at h1
      simpa using h1
    have col (j) : ∑ i, z i j = d * size c j := by
      have h1 := sum_congr (rfl : (univ : Finset (Fin n)) = univ) (fun i _ => h i j)
      rw [sum_add_distrib,hc,for_perm,add_mul,one_mul] at h1
      exact Nat.add_right_cancel h1
    obtain ⟨a,ha⟩ := ih z r col
    refine ⟨Fin.cons e a, fun i j => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ha]
    rw [add_comm,h]

/-- Decomposition of a regular multigraph into perfect matchings. -/
theorem decompose (x : Fin n → Fin n → ℕ)
    (hr : ∀ i, ∑ j, x i j = d) (hc : ∀ j, ∑ i, x i j = d) :
    ∃ a : Fin d → Equiv.Perm (Fin n),
      ∀ i j, ∑ k, (if a k i = j then (1:ℕ) else 0) = x i j := by
  apply allocate (fun i => i) x hr
  intro j
  rw [hc, ← for_perm _ (Equiv.refl _) j]
  simp

/- Packets allocated to a class can be placed in its individual columns
without repetitions on either side. -/
omit [Fintype ι] in
theorem place (c : Fin n → ι) (g : Fin n → Fin n → ι)
    (hr : ∀ i j, size (g i) j = size c j)
    (hc : ∀ v j, size (fun i => g i v) j = size c j) :
    ∃ P : Layout n, ∀ i k, g i (P.pos i k) = c k := by
  classical
  let A (j : ι) (i v : Fin n) : ℕ := if g i v = j then 1 else 0
  have r (j i) : ∑ v, A j i v = size c j := by
    rw [← hr i]
    exact (for_perm (g i) (Equiv.refl _) j)
  have s (j v) : ∑ i, A j i v = size c j := by
    rw [← hc v]
    exact (for_perm (fun i => g i v) (Equiv.refl _) j)
  choose a ha using fun j => decompose (A j) (r j) (s j)
  have cnt (j i v) : #{k | a j k i = v} = A j i v := by
    simpa only [sum_boole,Nat.cast_id] using ha j i v
  have atj (j) (k : Fin (size c j)) (i) : g i (a j k i) = j := by
    have h : 0 < A j i (a j k i) := by
      rw [← cnt]
      exact card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    unfold A at h
    split at h
    · assumption
    · omega
  have inj (j i) : Function.Injective (fun k => a j k i) := by
    intro x y eq
    have h : #{k | a j k i = a j y i} ≤ 1 := by
      rw [cnt]; unfold A; split <;> decide
    exact card_le_one_iff.mp h (mem_filter.mpr ⟨mem_univ _,eq⟩)
      (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  let index (j) : {u // c u = j} ≃ Fin (size c j) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; rfl)
  let e (k : Fin n) := a (c k) (index (c k) ⟨k,rfl⟩)
  have want (i k) : g i (e k i) = c k := atj _ _ i
  have he (i) (j) (k) (hk : c k = j) : e k i = a j (index j ⟨k,hk⟩) i := by
    subst j; rfl
  have hrow (i) : Function.Injective (fun k => e k i) := by
    intro k l eq
    change e k i = e l i at eq
    have h : c k = c l := (want i k).symm.trans ((congrArg (g i) eq).trans (want i l))
    rw [he i (c l) k h,he i (c l) l rfl] at eq
    exact congrArg Subtype.val ((index (c l)).injective (inj (c l) i eq))
  exact ⟨⟨fun i => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hrow i)),
    fun k => (e k).bijective⟩,want⟩

end Balance.Groups
