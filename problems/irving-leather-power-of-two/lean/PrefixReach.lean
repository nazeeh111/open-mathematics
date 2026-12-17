import Meeting
import PrefixCounts
import Mathlib.Tactic.Linarith

/-!
# Total reach of the first h partners

We can choose a cutoff on each line. Across every actual partnership,
the two cutoffs may differ by at most one. All supports are taken from
the given permutations, with all changes in one time step treated as
a single event.
-/

namespace IrvingLeather.Prefix
open Finset IrvingLeather.Meeting
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ}

lemma paid (t : Label n → ℕ) (s : Label n → Finset (Label n)) (T h : ℕ)
    (inj : Set.InjOn t (met t T : Set (Label n)))
    (y : Label n) (hy : t y ≤ T) (B : Finset (Label n))
    (hb : ∀ z, t z < t y → y ∉ s z → z ∈ B) :
    min (rank t y) h ≤ #B + deposit t s T h y := by
  let P := (early t T h).filter fun i => t i < t y
  have sub : (P.filter fun i => y ∉ s i) ⊆ B := by
    intro z hz
    obtain ⟨ha,hh⟩ := mem_filter.mp hz
    exact hb z (mem_filter.mp ha).2 hh
  have a := card_le_card sub
  have b := filter_card_add_filter_neg_card_eq_card (s := P) (fun i => y ∈ s i)
  have c : #P = min (rank t y) h := prior_card t T h inj hy
  have d : deposit t s T h y = #(P.filter fun i => y ∈ s i) := by
    simp only [deposit,if_pos hy,P,filter_filter]
  rw [d,← c,← b,add_comm]
  exact Nat.add_le_add_right a _

lemma pair_bound (i j h k u v d e s z : ℕ)
    (a : min i h ≤ u + d) (b : min j k ≤ v + e)
    (c : u+v+z ≤ s) (hk : h ≤ k+1) (kh : k ≤ h+1)
    (hz : z = 0 ∨ (i = 0 ∧ j = 0 ∧ 0 < h ∧ 0 < k)) :
    2 * ((if i < h then i else 0) + (if j < k then j else 0) + z) ≤
    (if i < h then s else 0) + (if j < k then s else 0) + 2*(d+e) := by
  split_ifs <;> omega

variable (π : ℕ → Equiv.Perm (Fin n)) (T : ℕ)

def arrival (a b : Label n) :=
  Nat.find (show ∃ t, π t a = b ∨ T < t from ⟨T+1,Or.inr (Nat.lt_succ_self _)⟩)

lemma arrives {a b : Label n} (h : arrival π T a b ≤ T) :
    π (arrival π T a b) a = b := by
  have got : π (arrival π T a b) a = b ∨ T < arrival π T a b :=
    Nat.find_spec (show ∃ t, π t a = b ∨ T < t from ⟨T+1,Or.inr (Nat.lt_succ_self _)⟩)
  exact got.resolve_right (Nat.not_lt.mpr h)

def scope (a b : Label n) := past π (arrival π T a b) a

abbrev W (a : Label n) (h : ℕ) := early (arrival π T a) T h
abbrev M (b : Label n) (h : ℕ) := early (fun a => arrival π T a b) T h

lemma man_inj (a : Label n) :
    Set.InjOn (arrival π T a) (met (arrival π T a) T : Set (Label n)) := by
  intro x hx y hy h
  rw [← arrives π T (a := a) (b := x) (mem_filter.mp hx).2,
      ← arrives π T (a := a) (b := y) (mem_filter.mp hy).2]
  rw [h]

lemma woman_inj (b : Label n) :
    Set.InjOn (fun a => arrival π T a b)
      (met (fun a => arrival π T a b) T : Set (Label n)) := by
  intro x hx y hy h
  have hx' := arrives π T (a := x) (b := b) (mem_filter.mp hx).2
  change arrival π T x b = arrival π T y b at h
  rw [h] at hx'
  exact (π _).injective (hx'.trans
    (arrives π T (a := y) (b := b) (mem_filter.mp hy).2).symm)

variable (init : π 0 = Equiv.refl (Fin n))

include init in
lemma own (a : Label n) : arrival π T a a = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold arrival
  apply Nat.find_min'
  exact Or.inl (by rw [init]; rfl)

include init in
lemma man_cover (a : Label n) (h : ℕ) :
    (∑ y ∈ W π T a h, rank (arrival π T a) y) + #(W π T a h) +
      (∑ y, deposit (arrival π T a) (scope π T a) T h y) ≤
      ∑ y ∈ W π T a h, #(scope π T a y) := by
  apply coverage
  intro y hy z hz
  apply on_man π a hz
  have e := arrives π T (a := a) (b := z) (hz.trans hy)
  have b := partner_mem π init (arrival π T a z) a
  rwa [e] at b

lemma woman_cover (b : Label n) (k : ℕ) :
    (∑ x ∈ M π T b k, rank (fun a => arrival π T a b) x) + #(M π T b k) +
      (∑ x, deposit (fun a => arrival π T a b) (fun a => scope π T a b) T k x) ≤
      ∑ x ∈ M π T b k, #(scope π T x b) := by
  apply coverage
  intro y hy z hz
  have e := on_woman π b hz
  rw [show (π (arrival π T z b)).symm b = z by
      apply (π (arrival π T z b)).injective
      rw [Equiv.apply_symm_apply]
      exact (arrives π T (hz.trans hy)).symm,
      show (π (arrival π T y b)).symm b = y by
      apply (π (arrival π T y b)).injective
      rw [Equiv.apply_symm_apply]
      exact (arrives π T hy).symm] at e
  exact e (man_mem π _ _)

include init in
lemma pairwise (a b : Label n) (h k : ℕ) (hp : 0 < h) (kp : 0 < k)
    (hk : h ≤ k+1) (kh : k ≤ h+1) :
    2 * (weight (W π T a h) (rank (arrival π T a)) b +
      weight (M π T b k) (rank fun x => arrival π T x b) a + (if a = b then 1 else 0)) ≤
    weight (W π T a h) (fun y => #(scope π T a y)) b +
      weight (M π T b k) (fun x => #(scope π T x b)) a +
    2 * (deposit (arrival π T a) (scope π T a) T h b +
      deposit (fun x => arrival π T x b) (fun x => scope π T x b) T k a) := by
  by_cases hm : arrival π T a b ≤ T
  · let l := arrival π T a b
    have m := paid (arrival π T a) (scope π T a) T h (man_inj π T a) b hm
      (womenBefore π l a b) (by
        intro y lt hy
        exact mem_filter.mpr ⟨mem_univ _,arrival π T a y,lt.le,
          arrives π T (lt.le.trans hm),hy⟩)
    have w := paid (fun x => arrival π T x b) (fun x => scope π T x b) T k
      (woman_inj π T b) a hm (menBefore π l a b) (by
        intro x lt hx
        exact mem_filter.mpr ⟨mem_univ _,arrival π T x b,lt.le,
          arrives π T (lt.le.trans hm),hx⟩)
    have c : #(womenBefore π l a b) + #(menBefore π l a b) +
        (if a = b then 1 else 0) ≤ #(scope π T a b) := by
      by_cases e : a = b
      · subst b
        simp [l,scope,own π T init,womenBefore,menBefore,past,init]
        ext x
        simp only [mem_filter,mem_univ,true_and]
        exact ⟨fun h => False.elim (h.2 h.1.symm), fun h => by simp at h⟩
      · rw [if_neg e,add_zero]
        exact meeting_time π l a b init (arrives π T hm)
    simp only [weight,W,M,early,met,mem_filter,mem_univ,true_and,hm]
    apply pair_bound _ _ _ _ _ _ _ _ _ _ m w c hk kh
    by_cases e : a = b
    · subst b
      right
      simp [rank,own π T init,hp,kp]
    · exact Or.inl (if_neg e)
  · have e : a ≠ b := fun h => hm (by rw [← h,own π T init]; exact Nat.zero_le _)
    simp [weight,W,M,early,met,e,hm,deposit]

#print axioms pairwise
end
end IrvingLeather.Prefix
