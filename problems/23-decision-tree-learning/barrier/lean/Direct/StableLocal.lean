import Direct.StableBuild
import Direct.DepthTop

/-! Search for just the missing certificate coordinates at an input. The success count is uniform. -/

open Finset UniformBarrier Direct.Oracle Direct.Primes Direct.Primes.Depth
open scoped Classical
noncomputable section
namespace Direct.Stability
set_option maxHeartbeats 1900000

variable {I : Type} [DecidableEq I] [Fintype I] {f : Fn I}
  {P : Finset I} {d k : ℕ} {x : Input I}

def need (f : Fn I) (x : Input I) := univ.filter fun i => f x ≠ f (turn i x)

theorem contained (m : Mono f P x) : need f x ⊆ P := by
  intro i hi
  by_contra outside
  have agree : Agrees P (turn i x) x := by
    intro j hj
    have ne : j ≠ i := fun h => outside (h ▸ hj)
    simp [turn,ne]
  exact (mem_filter.mp hi).2 (m _ agree).symm

theorem sum_need (f : Fn I) : (∑ x, (need f x).card) = mass f := by
  unfold need mass edges ham
  simp only [card_filter,Function.comp_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  by_cases h : f x = f (turn i x) <;> simp [h]

theorem fits (real : Realized d f) (x : Input I) :
    ∃ S, Mono f S x ∧ S.card ≤ d ∧ need f x ⊆ S := by
  obtain ⟨T,bnd,rfl⟩ := real
  obtain ⟨S,c,m⟩ := small_path T x
  exact ⟨S,m,c.trans bnd,contained m⟩

def possible (d k : ℕ) (f : Fn I) (x : Input I) (S : Finset I) :=
  S.card ≤ 3*k ∧ (need f x ∪ S).card ≤ d ∧ Mono f (need f x ∪ S) x

def explain (d k : ℕ) (f : Fn I) (x : Input I) :=
  if p : ∃ S, possible d k f x S then need f x ∪ p.choose else ∅

theorem short (d k : ℕ) (f : Fn I) (x : Input I) : (explain d k f x).card ≤ d := by
  rw [explain]
  split
  next p => exact p.choose_spec.2.1
  next => simp

theorem enough (real : Realized d f) (small : d ≤ (need f x).card + 3*k) :
    Mono f (explain d k f x) x := by
  have h : ∃ S, possible d k f x S := by
    obtain ⟨S,m,c,sub⟩ := fits real x
    have eq : need f x ∪ (S \ need f x) = S := by
      ext i
      simp only [mem_union,mem_sdiff]
      constructor
      · rintro (a|b)
        · exact sub a
        exact b.1
      intro a
      by_cases b : i ∈ need f x
      · exact .inl b
      exact .inr ⟨a,b⟩
    refine ⟨S \ need f x,?_,?_⟩
    · have h := card_sdiff_add_card_inter S (need f x)
      rw [inter_eq_right.mpr sub] at h
      omega
    rw [eq]
    exact ⟨c,m⟩
  rw [explain,dif_pos h]
  exact h.choose_spec.2.2

theorem local_success (real : Realized d f)
    (almost : d*Fintype.card (Input I) ≤ mass f + k*Fintype.card (Input I)) :
    2*Fintype.card (Input I) ≤
    3*(univ.filter fun x => Mono f (explain d k f x) x).card := by
  let E := fun x => Mono f (explain d k f x) x
  let B := univ.filter fun x => ¬ E x
  have lower : B.card*(3*k+1) + mass f ≤ Fintype.card (Input I)*d := by
    calc
      _ = (∑ x ∈ B, (3*k+1)) + ∑ x, (need f x).card := by
        rw [sum_need,sum_const,smul_eq_mul]
      _ = ∑ x, ((if ¬ E x then 3*k+1 else 0) + (need f x).card) := by
        unfold B
        rw [sum_filter,← sum_add_distrib]
      _ ≤ ∑ _x : Input I, d := by
        apply sum_le_sum
        intro x _
        obtain ⟨S,_,c,sub⟩ := fits real x
        have bound := card_le_card sub
        split
        next bad =>
          have h : ¬ d ≤ (need f x).card + 3*k := fun low => bad (enough real low)
          omega
        next => omega
      _ = _ := by simp
  rw [Nat.mul_comm (Fintype.card (Input I)) d] at lower
  have h : 3*B.card ≤ Fintype.card (Input I) := by
    by_contra! bad
    have hi := Nat.mul_le_mul_left k bad.le
    have m : B.card*(3*k+1) = k*(3*B.card)+B.card := by ring
    omega
  have all : (univ.filter E).card + B.card = Fintype.card (Input I) := by
    unfold B
    rw [card_filter,card_filter,← sum_add_distrib]
    have full : (∑ _x : Input I, (1:ℕ)) = Fintype.card (Input I) := by simp
    refine Eq.trans (sum_congr rfl ?_) full
    intro x _
    by_cases m : E x <;> simp [m] <;> exact m
  change 2*Fintype.card (Input I) ≤ 3*(univ.filter E).card
  omega

end Direct.Stability
