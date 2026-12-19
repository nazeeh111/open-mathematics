import PrefixReach
import Mathlib.Tactic.Ring

/-!
# Selective support estimates

Any collection of meetings may be retained, including all initial
couples. Time stamps ignore omitted meetings when taking ranks.
Supports are always computed from the original sequence of permutations.
-/
namespace IrvingLeather.Prefix.Selected
open Finset IrvingLeather.Meeting
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

variable {n : ℕ}
variable (π : ℕ → Equiv.Perm (Fin n)) (T : ℕ)
variable (init : π 0 = Equiv.refl (Fin n))
variable (keep : Label n → Label n → Prop)

def time (a b : Label n) : ℕ :=
  if a = b ∨ keep a b then arrival π T a b else T+1

def support (a b : Label n) := past π (time π T keep a b) a

lemma occurs {a b : Label n} (h : time π T keep a b ≤ T) :
    π (time π T keep a b) a = b := by
  unfold time at *
  split at h
  · rename_i h'
    rw [if_pos h']
    exact arrives π T h
  · omega

include init in
lemma initial (a : Label n) : time π T keep a a = 0 := by
  simp [time, own π T init]

abbrev W (a : Label n) (h : ℕ) := early (time π T keep a) T h
abbrev M (b : Label n) (h : ℕ) := early (fun a => time π T keep a b) T h

lemma man_inj (a : Label n) :
    Set.InjOn (time π T keep a) (met (time π T keep a) T : Set (Label n)) := by
  intro x hx y hy h
  rw [← occurs π T keep (a := a) (b := x) (mem_filter.mp hx).2,
      ← occurs π T keep (a := a) (b := y) (mem_filter.mp hy).2]
  rw [h]

lemma woman_inj (b : Label n) :
    Set.InjOn (fun a => time π T keep a b)
      (met (fun a => time π T keep a b) T : Set (Label n)) := by
  intro x hx y hy h
  have hx' := occurs π T keep (a := x) (b := b) (mem_filter.mp hx).2
  change time π T keep x b = time π T keep y b at h
  rw [h] at hx'
  exact (π _).injective (hx'.trans
    (occurs π T keep (a := y) (b := b) (mem_filter.mp hy).2).symm)

include init in
lemma man_cover (a : Label n) (h : ℕ) :
    (∑ y ∈ W π T keep a h, rank (time π T keep a) y) + #(W π T keep a h) +
      (∑ y, deposit (time π T keep a) (support π T keep a) T h y) ≤
      ∑ y ∈ W π T keep a h, #(support π T keep a y) := by
  apply coverage
  intro y hy z hz
  apply on_man π a hz
  have e := occurs π T keep (a := a) (b := z) (hz.trans hy)
  have b := partner_mem π init (time π T keep a z) a
  rwa [e] at b

lemma woman_cover (b : Label n) (k : ℕ) :
    (∑ x ∈ M π T keep b k, rank (fun a => time π T keep a b) x) + #(M π T keep b k) +
      (∑ x, deposit (fun a => time π T keep a b) (fun a => support π T keep a b) T k x) ≤
      ∑ x ∈ M π T keep b k, #(support π T keep x b) := by
  apply coverage
  intro y hy z hz
  have e := on_woman π b hz
  rw [show (π (time π T keep z b)).symm b = z by
      apply (π (time π T keep z b)).injective
      rw [Equiv.apply_symm_apply]
      exact (occurs π T keep (hz.trans hy)).symm,
      show (π (time π T keep y b)).symm b = y by
      apply (π (time π T keep y b)).injective
      rw [Equiv.apply_symm_apply]
      exact (occurs π T keep hy).symm] at e
  exact e (man_mem π _ _)

include init in
lemma pairwise (a b : Label n) (h k : ℕ) (hp : 0 < h) (kp : 0 < k)
    (hk : h ≤ k+1) (kh : k ≤ h+1) :
    2 * (weight (W π T keep a h) (rank (time π T keep a)) b +
      weight (M π T keep b k) (rank fun x => time π T keep x b) a + (if a = b then 1 else 0)) ≤
    weight (W π T keep a h) (fun y => #(support π T keep a y)) b +
      weight (M π T keep b k) (fun x => #(support π T keep x b)) a +
    2 * (deposit (time π T keep a) (support π T keep a) T h b +
      deposit (fun x => time π T keep x b) (fun x => support π T keep x b) T k a) := by
  by_cases hm : time π T keep a b ≤ T
  · let l := time π T keep a b
    have m := paid (time π T keep a) (support π T keep a) T h (man_inj π T keep a) b hm
      (womenBefore π l a b) (by
        intro y lt hy
        exact mem_filter.mpr ⟨mem_univ _,time π T keep a y,lt.le,
          occurs π T keep (lt.le.trans hm),hy⟩)
    have w := paid (fun x => time π T keep x b) (fun x => support π T keep x b) T k
      (woman_inj π T keep b) a hm (menBefore π l a b) (by
        intro x lt hx
        exact mem_filter.mpr ⟨mem_univ _,time π T keep x b,lt.le,
          occurs π T keep (lt.le.trans hm),hx⟩)
    have c : #(womenBefore π l a b) + #(menBefore π l a b) +
        (if a = b then 1 else 0) ≤ #(support π T keep a b) := by
      by_cases e : a = b
      · subst b
        simp [l,support,initial π T init keep,womenBefore,menBefore,past,init]
        ext x
        simp only [mem_filter,mem_univ,true_and]
        exact ⟨fun h => False.elim (h.2 h.1.symm), fun h => by simp at h⟩
      · rw [if_neg e,add_zero]
        exact meeting_time π l a b init (occurs π T keep hm)
    simp only [weight,W,M,early,met,mem_filter,mem_univ,true_and,hm]
    apply pair_bound _ _ _ _ _ _ _ _ _ _ m w c hk kh
    by_cases e : a = b
    · subst b
      right
      simp [rank,initial π T init keep,hp,kp]
    · exact Or.inl (if_neg e)
  · have e : a ≠ b := fun h => hm (by rw [← h,initial π T init keep]; exact Nat.zero_le _)
    simp [weight,W,M,early,met,e,hm,deposit]

variable (h k : Label n → ℕ)
variable (pos : ∀ a, 0 < h a) (pos' : ∀ b, 0 < k b)
variable (adj : ∀ a b, time π T keep a b ≤ T → h a ≤ k b + 1 ∧ k b ≤ h a + 1)

include init pos pos' adj in
theorem selected_total :
    2 * ((∑ a, #(W π T keep a (h a)) ^ 2) + (∑ b, #(M π T keep b (k b)) ^ 2) + n) ≤
    3 * ((∑ a, ∑ b ∈ W π T keep a (h a), #(support π T keep a b)) +
      (∑ b, ∑ a ∈ M π T keep b (k b), #(support π T keep a b))) := by
  have p (a b : Label n) :
      2 * (weight (W π T keep a (h a)) (rank (time π T keep a)) b +
        weight (M π T keep b (k b)) (rank fun x => time π T keep x b) a +
        (if a = b then 1 else 0)) ≤
      weight (W π T keep a (h a)) (fun y => #(support π T keep a y)) b +
        weight (M π T keep b (k b)) (fun x => #(support π T keep x b)) a +
      2 * (deposit (time π T keep a) (support π T keep a) T (h a) b +
        deposit (fun x => time π T keep x b) (fun x => support π T keep x b) T (k b) a) := by
    by_cases hm : time π T keep a b ≤ T
    · exact pairwise π T init keep a b (h a) (k b) (pos a) (pos' b)
        (adj a b hm).1 (adj a b hm).2
    · have e : a ≠ b := fun h => hm (by rw [← h,initial π T init keep]; exact Nat.zero_le _)
      simp [weight,W,M,early,met,e,hm,deposit]
  have tot := sum_le_sum (s := univ) (fun a _ =>
    sum_le_sum (s := univ) fun b _ => p a b)
  have co₁ := sum_le_sum (s := univ) fun a _ => man_cover π T init keep a (h a)
  have co₂ := sum_le_sum (s := univ) fun b _ => woman_cover π T keep b (k b)
  have r₁ := sum_congr (s₁ := univ) rfl fun a _ =>
    rank_sum (time π T keep a) T (h a) (man_inj π T keep a)
  have r₂ := sum_congr (s₁ := univ) rfl fun b _ =>
    rank_sum (fun a => time π T keep a b) T (k b) (woman_inj π T keep b)
  simp only [sum_add_distrib, ← Finset.mul_sum] at co₁ co₂ r₁ r₂ tot
  rw [sum_comm (f := fun a b => weight (M π T keep b (k b))
      (rank fun x => time π T keep x b) a),
    sum_comm (f := fun a b => weight (M π T keep b (k b))
      (fun x => #(support π T keep x b)) a),
    sum_comm (f := fun a b => deposit (fun x => time π T keep x b)
      (fun x => support π T keep x b) T (k b) a)] at tot
  have diag : (∑ a : Label n, ∑ b : Label n, (if a = b then 1 else 0 : ℕ)) = n := by
    simp [Label]
  simp only [diag, W, M, weight_sum] at tot
  simp only [W,M,sq] at co₁ co₂ ⊢
  omega


#print axioms selected_total
end
end IrvingLeather.Prefix.Selected
