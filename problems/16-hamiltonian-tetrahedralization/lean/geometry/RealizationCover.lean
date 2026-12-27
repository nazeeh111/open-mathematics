import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.SDiff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
A finite counting lemma for the realization argument. Every member of a
cover is a set of words. At each position, knowing at most one *other*
letter rules out some value in that position. The position inspected
can differ between members of the cover. No geometric hypothesis is used.
-/
namespace RealizationCover
open Finset

private theorem fiber_bound {X Y : Type*} [DecidableEq Y]
    (S : Finset X) (f : X → Y) (w M R : ℕ) (hm : #(S.image f) ≤ M)
    (h : ∀ y ∈ S.image f, #(S.filter (fun v => f v = y)) * w ≤ R) :
    #S * w ≤ M * R := by
  calc
    #S * w = (∑ y ∈ S.image f, #(S.filter (fun v => f v = y))) * w :=
      congrArg (· * w) (card_eq_sum_card_image f S)
    _ = ∑ y ∈ S.image f, #(S.filter (fun v => f v = y)) * w := sum_mul _ _ _
    _ ≤ ∑ _y ∈ S.image f, R := sum_le_sum h
    _ = #(S.image f) * R := by simp
    _ ≤ M * R := Nat.mul_le_mul_right _ hm

variable {ι α : Type*} [DecidableEq ι] [Fintype α]

/-- Words in S agree outside U. -/
def Fixed (U : Finset ι) (S : Finset (ι → α)) : Prop :=
  ∀ f ∈ S, ∀ g ∈ S, ∀ i, i ∉ U → f i = g i

/-- In every nonempty fiber at the other position there is a forbidden letter. -/
def Restricted (U : Finset ι) (S : Finset (ι → α)) : Prop :=
  ∀ i ∈ U, ∃ d : Finset ι, d ⊆ U ∧ i ∉ d ∧ #d ≤ 1 ∧
    ∀ f ∈ S, ∃ c : α, ∀ g ∈ S, (∀ j ∈ d, g j = f j) → g i ≠ c

omit [Fintype α] in
private theorem inherit_restriction {U V : Finset ι} {C S : Finset (ι → α)}
    (hv : V ⊆ U) (hc : C ⊆ S) (hr : Restricted U S) (h : Fixed V C) : Restricted V C := by
  intro i hi
  obtain ⟨d, _, hn, hs, ht⟩ := hr i (hv hi)
  refine ⟨d ∩ V, inter_subset_right, fun h' => hn (mem_inter.mp h').1,
    (card_le_card inter_subset_left).trans hs, ?_⟩
  intro f hf
  obtain ⟨c, hh⟩ := ht f (hc hf)
  refine ⟨c, fun g hg he => hh g (hc hg) ?_⟩
  intro j hj
  by_cases hm : j ∈ V
  · exact he j (mem_inter.mpr ⟨hj, hm⟩)
  · exact h g hg f hf j hm

/-- Fixing at most two letters at once saves a factor of (q-1)/q. -/
theorem slice_bound (k : ℕ) (U : Finset ι) (S : Finset (ι → α))
    (hk : 2*k ≤ #U + 1) (hf : Fixed U S) (hr : Restricted U S) :
    #S * Fintype.card α ^ k ≤ Fintype.card α ^ #U * (Fintype.card α - 1) ^ k := by
  classical
  let q := Fintype.card α
  induction k generalizing U S with
  | zero =>
    let key := fun (f : ι → α) (i : ↥U) => f i
    have bound : #S ≤ #(univ : Finset (↥U → α)) := by
      refine card_le_card_of_injOn key (fun _ _ => mem_univ _) ?_
      intro f h1 g h2 hfg
      funext i
      by_cases hi : i ∈ U
      · exact congrFun hfg ⟨i,hi⟩
      · exact hf f h1 g h2 i hi
    simpa [Fintype.card_fun] using bound
  | succ k ih =>
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < #U by omega)
    obtain ⟨d, hd, hn, hs, ht⟩ := hr i hi
    let V := U \ insert i d
    let key := fun (f : ι → α) (x : ↥d) => f x
    have hsub : insert i d ⊆ U := insert_subset hi hd
    have n : #U = #V + (#d + 1) := by
      have hh := card_sdiff_add_card_eq_card hsub
      rw [card_insert_of_not_mem hn] at hh
      exact hh.symm
    have sub : V ⊆ U := sdiff_subset
    have small : #(S.image key) ≤ q ^ #d := by
      simpa [q, Fintype.card_fun] using (S.image key).card_le_univ
    have recbound : #S * q ^ k ≤ q ^ #d * ((q-1) * (q ^ #V * (q-1)^k)) := by
      apply fiber_bound S key _ _ _ small
      intro y hy
      obtain ⟨f, h1, rfl⟩ := mem_image.mp hy
      let B := S.filter (fun g => key g = key f)
      obtain ⟨c, hh⟩ := ht f h1
      have lim : #(B.image (fun g => g i)) ≤ q-1 := by
        have subB : B.image (fun g => g i) ⊆ univ.erase c := by
          intro a ha
          obtain ⟨g, h2, rfl⟩ := mem_image.mp ha
          obtain ⟨h3,h4⟩ := mem_filter.mp h2
          exact mem_erase.mpr ⟨hh g h3 (fun j hj => congrFun h4 ⟨j,hj⟩), mem_univ _⟩
        simpa [q, card_erase_of_mem (mem_univ c)] using card_le_card subB
      apply fiber_bound B (fun g => g i) _ _ _ lim
      intro a _
      let C := B.filter (fun g => g i = a)
      have subC : C ⊆ S := (filter_subset _ _).trans (filter_subset _ _)
      have constC : Fixed V C := by
        intro g hg t ht' j hj
        obtain ⟨h2,ha⟩ := mem_filter.mp hg
        obtain ⟨h3,hb⟩ := mem_filter.mp ht'
        obtain ⟨h4,hg'⟩ := mem_filter.mp h2
        obtain ⟨h5,ht''⟩ := mem_filter.mp h3
        by_cases hu : j ∈ U
        · have hj' : j ∈ insert i d := by
            exact Classical.byContradiction (fun hz => hj (mem_sdiff.mpr ⟨hu, hz⟩))
          rcases mem_insert.mp hj' with rfl | hd'
          · exact ha.trans hb.symm
          · exact congrFun (hg'.trans ht''.symm) ⟨j,hd'⟩
        · exact hf g h4 t h5 j hu
      exact ih V C (by omega) constC (inherit_restriction sub subC hr constC)
    change #S * q^(k+1) ≤ q^#U * (q-1)^(k+1)
    calc
      #S * q^(k+1) = #S * q^k * q := by rw [pow_succ, mul_assoc]
      _ ≤ q ^ #d * ((q-1) * (q ^ #V * (q-1)^k)) * q :=
        Nat.mul_le_mul_right _ recbound
      _ = q^#U * (q-1)^(k+1) := by
        rw [n, pow_add, pow_succ, pow_succ]
        ring

/-- Lower bound for a finite family covering every word. -/
theorem cover_bound {κ : Type*} [Fintype ι] [Fintype κ] [Nonempty α]
    (C : κ → Finset (ι → α)) (k : ℕ) (hk : 2*k ≤ Fintype.card ι + 1)
    (hr : ∀ a, Restricted univ (C a)) (hc : ∀ f, ∃ a, f ∈ C a) :
    Fintype.card α ^ k ≤ Fintype.card κ * (Fintype.card α - 1) ^ k := by
  classical
  let q := Fintype.card α
  let n := Fintype.card ι
  have all : (univ.biUnion C) = univ := by
    ext f
    simp [hc f]
  have hsum : q^n ≤ ∑ a, #(C a) := by
    have hb := card_biUnion_le (s := univ) (t := C)
    rw [all] at hb
    simpa [q, n, Fintype.card_fun] using hb
  apply Nat.le_of_mul_le_mul_right (c := q^n) _ (pow_pos Fintype.card_pos n)
  change q^k * q^n ≤ Fintype.card κ * (q-1)^k * q^n
  calc
    q^k * q^n = q^n * q^k := Nat.mul_comm _ _
    _ ≤ (∑ a, #(C a)) * q^k := Nat.mul_le_mul_right _ hsum
    _ = ∑ a, #(C a) * q^k := sum_mul _ _ _
    _ ≤ ∑ _a : κ, q^n * (q-1)^k := by
      apply sum_le_sum
      intro a _
      simpa [q, n] using slice_bound k univ (C a) (by simpa) (by simp [Fixed]) (hr a)
    _ = Fintype.card κ * (q-1)^k * q^n := by simp; ring

#print axioms slice_bound
#print axioms cover_bound
end RealizationCover
