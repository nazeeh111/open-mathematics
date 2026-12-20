import Balance
import Mathlib.Combinatorics.Hall.Finite

/-!
# Completing position tables and realizing grouped distances

A partial table specifies arbitrary permutations on a set of marked rows.
The only Latin hypothesis on those rows is injectivity down each symbol.
Hall's theorem supplies the unmarked rows. The sums on each pattern class
and its fixed order of the two rows determine the distance after completion.
-/
namespace Balance.Groups
open Finset

variable {n : ℕ}

theorem regular_matching (a : Fin n → Finset (Fin n)) (k : ℕ) (hk : 0 < k)
    (ha : ∀ i, #(a i) = k) (hb : ∀ j, #{i | j ∈ a i} = k) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, e i ∈ a i := by
  have hall (s : Finset (Fin n)) : #s ≤ #(s.biUnion a) := by
    let t := s.biUnion a
    let v (i j : Fin n) : ℕ := if j ∈ a i then 1 else 0
    have hrow (i : Fin n) (hi : i ∈ s) : ∑ j ∈ t, v i j = k := by
      have hsub : a i ⊆ t := fun j hj => mem_biUnion.mpr ⟨i,hi,hj⟩
      have heq : t.filter (· ∈ a i) = a i := by
        ext j
        simp only [mem_filter]
        exact and_iff_right_of_imp (fun h => hsub h)
      unfold v
      rw [sum_boole, heq, ha]
      simp
    have hcol (j : Fin n) : ∑ i ∈ s, v i j ≤ k := by
      calc
        _ ≤ ∑ i, v i j := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = k := by simp only [v, sum_boole, hb, Nat.cast_id]
    apply Nat.le_of_mul_le_mul_right _ hk
    calc
      #s * k = ∑ i ∈ s, ∑ j ∈ t, v i j := by
        rw [sum_congr rfl hrow]
        simp
      _ = ∑ j ∈ t, ∑ i ∈ s, v i j := sum_comm
      _ ≤ ∑ _j ∈ t, k := sum_le_sum fun j _ => hcol j
      _ = #(s.biUnion a) * k := by simp [t]
  obtain ⟨f,hf,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' a).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),h⟩

abbrev Rows (n : ℕ) := Fin n → Equiv.Perm (Fin n)

def PartialLatin (p : Rows n) (s : Finset (Fin n)) : Prop :=
  ∀ j : Fin n, Set.InjOn (fun r => p r j) (↑s : Set (Fin n))

lemma extend_one (p : Rows n) (s : Finset (Fin n))
    (hp : PartialLatin p s) (hs : #s < n) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, ∀ r ∈ s, p r i ≠ e i := by
  let a (i : Fin n) := (s.image fun r => p r i)ᶜ
  have hrow (i) : #(a i) = n-#s := by
    unfold a
    rw [card_compl, card_image_of_injOn (hp i), Fintype.card_fin]
  have hcol (j : Fin n) : #{i | j ∈ a i} = n-#s := by
    have hi : Set.InjOn (fun r => (p r).symm j) (↑s : Set (Fin n)) := by
      intro x hx y hy he
      apply hp ((p y).symm j) hx hy
      change (p x).symm j = (p y).symm j at he
      change p x _ = p y _
      conv_lhs => rw [← he]
      simp
    have he : (univ.filter fun i => j ∈ a i) =
        (s.image fun r => (p r).symm j)ᶜ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, a, mem_compl, mem_image]
      simp only [Equiv.symm_apply_eq, eq_comm (a := j)]
    rw [he, card_compl, card_image_of_injOn hi, Fintype.card_fin]
  obtain ⟨e,he⟩ := regular_matching a _ (by omega : 0 < n-#s) hrow hcol
  exact ⟨e,fun i r hr h => (mem_compl.mp (he i)) (mem_image.mpr ⟨r,hr,h⟩)⟩

theorem complete (p : Rows n) (s : Finset (Fin n)) (hp : PartialLatin p s) :
    ∃ P : Layout n, ∀ r ∈ s, P.pos r = p r := by
  classical
  by_cases h : s = univ
  · subst s
    have hinj (j : Fin n) : Function.Injective (fun r => p r j) := by
      intro r t he
      exact hp j (mem_univ r) (mem_univ t) he
    exact ⟨⟨p,fun j => Finite.injective_iff_bijective.mp (hinj j)⟩,fun _ _ => rfl⟩
  have hs : #s < n := by
    have := card_lt_card (ssubset_univ_iff.mpr h)
    simpa using this
  have h' : ∃ r, r ∉ s := by
    by_contra! hn
    exact h (eq_univ_of_forall hn)
  obtain ⟨r,hr⟩ := h'
  obtain ⟨e,he⟩ := extend_one p s hp hs
  let q : Rows n := fun i => if i = r then e else p i
  have hq (i) (hi : i ∈ s) : q i = p i := by
    have ne : i ≠ r := by rintro rfl; exact hr hi
    simp [q,ne]
  have ins : PartialLatin q (insert r s) := by
    intro j i hi l hl eq
    change q i j = q l j at eq
    change i ∈ insert r s at hi
    change l ∈ insert r s at hl
    rcases mem_insert.mp hi with hi' | hin
    · subst i
      rcases mem_insert.mp hl with hl' | hln
      · exact hl'.symm
      · rw [hq l hln] at eq
        exact False.elim (he j l hln (by simpa [q] using eq.symm))
    · rw [hq i hin] at eq
      rcases mem_insert.mp hl with hl' | hln
      · subst l
        exact False.elim (he j i hin (by simpa [q] using eq))
      · rw [hq l hln] at eq
        exact hp j hin hln eq
  obtain ⟨P,hP⟩ := complete q (insert r s) ins
  exact ⟨P,fun i hi => (hP i (mem_insert_of_mem hi)).trans (hq i hi)⟩
termination_by n - #s
decreasing_by
  have hlt : #s < #(insert r s) :=
    card_lt_card ⟨subset_insert _ _, fun h => hr (h (mem_insert_self _ _))⟩
  omega

/-- If the order cannot change on a class, the sum of distances is
the distance of the sums. -/
lemma class_distance (A : Finset (Fin n)) (x y : Fin n → ℤ)
    (h : (∀ u ∈ A, x u ≤ y u) ∨ (∀ u ∈ A, y u ≤ x u)) :
    ∑ u ∈ A, |x u-y u| = |∑ u ∈ A, x u - ∑ u ∈ A, y u| := by
  rcases h with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (sum_le_sum h)), ← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun u hu => abs_of_nonpos (sub_nonpos.mpr (h u hu))
  · rw [abs_of_nonneg (sub_nonneg.mpr (sum_le_sum h)), ← sum_sub_distrib]
    exact sum_congr rfl fun u hu => abs_of_nonneg (sub_nonneg.mpr (h u hu))

theorem four_intervals (x y z v : ℤ) (a : x ≤ y) (b : y ≤ z) (c : z ≤ v) :
    |x-v| + |z-y| - (|x-y| + |z-v|) = 2*(z-y) := by
  simp only [abs_eq_max_neg]
  omega


/-- Each group uses an interval of ranks in a pattern. The hypotheses here
are the two properties of these intervals used by the distance formula. -/
theorem realize {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset (Fin n)) (p : Rows n) (hp : PartialLatin p s)
    (pattern : Fin n → ι) (c : Fin n → ι → ℤ)
    (good : Fin n → Fin n → Prop)
    (mean : ∀ r ∈ s, ∀ j,
      ∑ u ∈ univ.filter (fun u => pattern u = j), ((p r u).val : ℤ) =
        (#{u | pattern u = j} : ℤ) * c r j)
    (ordered : ∀ r ∈ s, ∀ t ∈ s, good r t → ∀ j,
      (∀ u ∈ univ.filter (fun u => pattern u = j), (p r u).val ≤ (p t u).val) ∨
      (∀ u ∈ univ.filter (fun u => pattern u = j), (p t u).val ≤ (p r u).val)) :
    ∃ L : Fin n → Fin n → Fin n, ∃ hL : IsLatin L,
      ∀ r ∈ s, ∀ t ∈ s, good r t →
        (layoutOf hL).D r t = ∑ j, (#{u | pattern u = j} : ℤ) * |c r j - c t j| := by
  obtain ⟨P,hP⟩ := complete p s hp
  refine ⟨P.square,P.latin,?_⟩
  intro r hr t ht hrt
  simp only [Layout.D, Layout.recover, hP r hr, hP t ht]
  rw [← sum_fiberwise univ pattern (fun u => |((p r u).val : ℤ) - (p t u).val|)]
  refine sum_congr rfl fun j _ => ?_
  have h := ordered r hr t ht hrt j
  rw [class_distance _ (fun u => ((p r u).val : ℤ)) (fun u => ((p t u).val : ℤ))
    (by simpa only [Int.ofNat_le] using h)]
  rw [mean r hr j,mean t ht j,← mul_sub]
  rcases le_total 0 (c r j - c t j) with hpos | hneg
  · rw [abs_of_nonneg (mul_nonneg (Int.natCast_nonneg _) hpos), abs_of_nonneg hpos]
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hneg),
      abs_of_nonpos hneg, mul_neg]

end Balance.Groups
