import Direct.DepthBest
import Direct.DepthInject

/-! Existence of functions attaining the exact recurrence, label by label.
At depth zero the initial function is the opposite constant. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Depth.Selector

set_option maxHeartbeats 1800000

open Direct.Primes.Flow (canonical_record)
variable {I : Type} [DecidableEq I] [Fintype I] {f : Fn I} {b : Bool}
    {w : Bool → ℝ} {d : ℕ}

theorem nonneg (hq : ∀ b, 0 ≤ w b) (f : Fn I) (b : Bool) : 0 ≤ weight w f b :=
  mass_nn hq _ _ _

theorem constant_weight (hq : ∀ b, 0 ≤ w b) (b : Bool) :
    1 ≤ weight w (fun _ : Input I => b) b := by
  let z : Input I := fun _ => false
  have mem : record ∅ z ∈ allPrimes (fun _ => b) b :=
    mem_filter.mpr ⟨mem_univ _,canonical_record _ _,⟨fun _ _ => rfl,
      fun _ _ _ => empty_subset _⟩,rfl⟩
  have e := single_le_sum (f := fun p => cost w p.1 p.2)
    (fun _ _ => cost_nn hq _ _) mem
  simpa only [record,cost,prod_empty] using e

def append (f : Fn I) (b : Bool) (c : Bool) : Fn I := if c then fun _ => b else f

theorem plus (hq : ∀ b, 0 ≤ w b) (a : Avoid f b) :
    weight w f b + w true ≤ weight w (mux (append f b)) b := by
  have h := pay_pair hq (append f b) b
  have s := pay_single (c := true) (f := append f b) (b := b) hq a
  have nil := mass_nn hq (slice (append f b) b (some false)) Prod.fst Prod.snd
  have e : 1 ≤ weight w (append f b true) b := constant_weight hq b
  have g : weight w f b ≤ weight w (append f b false) b*weight w (append f b true) b :=
    le_mul_of_one_le_right (nonneg hq f b) e
  have t := mul_le_mul_of_nonneg_right e (hq true)
  rw [partition]
  linarith only [h,s,nil,g,t]

theorem square (hq : ∀ b, 0 ≤ w b) (a : Avoid f b) :
    weight w f b^2 + (w true+w false)*weight w f b ≤ weight w (mux (fun _ => f)) b := by
  have h := pay_pair hq (fun _ => f) b
  have l := pay_single (c := false) (f := fun _ => f) (b := b) hq a
  have r := pay_single (c := true) (f := fun _ => f) (b := b) hq a
  rw [partition]
  linarith only [h,l,r]

theorem achieve (h : Realized d f) (a : Avoid f b) (hq : ∀ b, 0 ≤ w b)
    (cmp : w false ≤ w true) (eq : weight w f b = best w d) :
    ∃ g : Fn (Place I), Realized (d+1) g ∧ Avoid g b ∧ weight w g b = best w (d+1) := by
  have exactUpper : ∀ g : Fn (Place I), Realized (d+1) g → Avoid g b →
      weight w g b ≤ best w (d+1) :=
    fun g r ok => upper _ w hq cmp _ r ok (all_valid g b)
  rcases le_total (weight w f b^2 + (w true+w false)*weight w f b) (weight w f b + w true) with p|p
  · let F := append f b
    have bound : Realized (d+1) (mux F) := by
      apply combine
      intro c
      cases c
      · exact h
      exact ⟨.leaf b,Nat.zero_le _,rfl⟩
    have diff : Avoid (mux F) b := avoid_branch (c := false) a
    refine ⟨_,bound,diff,le_antisymm (exactUpper _ bound diff) ?_⟩
    rw [best,← eq,max_eq_left p]
    exact plus hq a
  have bound := combine (f := fun _ => f) fun _ => h
  have diff : Avoid (mux (fun _ => f)) b := avoid_branch (c := false) a
  refine ⟨_,bound,diff,le_antisymm (exactUpper _ bound diff) ?_⟩
  rw [best,← eq,max_eq_right p]
  exact square hq a

theorem optimal (w : Bool → ℝ) (hq : ∀ b, 0 ≤ w b) (cmp : w false ≤ w true) (b : Bool) (n : ℕ) :
    ∃ (I : Type) (_ : DecidableEq I) (_ : Fintype I) (f : Fn I),
      Realized n f ∧ Avoid f b ∧ weight w f b = best w n := by
  induction n with
  | zero =>
    let f : Fn Empty := fun _ => !b
    have ne : (!b) ≠ b := by cases b <;> decide
    refine ⟨Empty,inferInstance,inferInstance,f,⟨.leaf (!b),le_rfl,rfl⟩,
      ⟨fun _ => false,ne⟩,?_⟩
    have empty : allPrimes f b = ∅ := eq_empty_iff_forall_not_mem.mpr
      fun p h => ne (mem_filter.mp h).2.2.2
    simp [weight,empty,mass,best]
  | succ n ih =>
    obtain ⟨I,dec,fin,f,r,a,e⟩ := ih
    obtain ⟨g,p,h,t⟩ := achieve r a hq cmp e
    exact ⟨Place I,inferInstance,inferInstance,g,p,h,t⟩

theorem positive (pos : ∀ b, 0 ≤ w b) (wp : 0 < w true) (d : ℕ) :
    0 < best w (d+1) := by
  rw [best]
  exact (add_pos_of_nonneg_of_pos (best_nonneg pos d) wp).trans_le (le_max_left _ _)

end Direct.Primes.Depth.Selector
