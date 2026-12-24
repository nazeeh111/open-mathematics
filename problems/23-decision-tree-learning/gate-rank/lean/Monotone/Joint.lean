import Monotone.Lifts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Powerset

/-! The size control uses only a single exact comparison tree.
A charge (S,x) is encoded by the original leaf and x with S toggled.
The tree can contain redundant and repeated tests. -/
namespace CubeTree.Tree
open Finset

variable {I : Type} [DecidableEq I] [Fintype I]

noncomputable def joint (t : Tree I) (S : Finset I) : Finset (I → Bool) := by
  classical
  exact univ.filter fun x => ∀ i ∈ S, t.reads x i

def encodeSet (S : Finset I) (x : I → Bool) : I → Bool :=
  fun i => if i ∈ S then !x i else x i

theorem joint_decode (t : Tree I) {A B : Finset I} {x y : I → Bool}
    (ha : x ∈ t.joint A) (hb : y ∈ t.joint B)
    (same : t.address x = t.address y) (eq : encodeSet A x = encodeSet B y) :
    A = B ∧ x = y := by
  classical
  have h := (mem_filter.mp ha).2
  have g := (mem_filter.mp hb).2
  have mask : A = B := by
    ext i
    have z := congrFun eq i
    constructor
    · intro hi
      by_contra hn
      have e := t.same_answers x y i same (h i hi)
      simp [encodeSet,hi,hn,e] at z
    · intro hi
      by_contra hn
      have e := t.same_answers y x i same.symm (g i hi)
      simp [encodeSet,hi,hn,e] at z
  subst B
  refine ⟨rfl, ?_⟩
  funext i
  have e := congrFun eq i
  by_cases hi : i ∈ A <;> simpa [encodeSet,hi] using e

theorem joint_total (t : Tree I) (pool : Finset (Finset I)) :
    (∑ S ∈ pool, (t.joint S).card) ≤ t.leaves * Fintype.card (I → Bool) := by
  classical
  let code : (Σ _ : Finset I, I → Bool) → ℕ × (I → Bool) :=
    fun p => (t.address p.2, encodeSet p.1 p.2)
  have bound : (pool.sigma t.joint).card ≤
      (range t.leaves ×ˢ (univ : Finset (I → Bool))).card := by
    refine card_le_card_of_injOn code ?_ ?_
    · intro p _
      exact mem_product.mpr ⟨mem_range.mpr (t.in_range p.2), mem_univ _⟩
    · rintro ⟨A,x⟩ hx ⟨B,y⟩ hy h
      obtain ⟨rfl,rfl⟩ := t.joint_decode (mem_sigma.mp hx).2 (mem_sigma.mp hy).2
        (congrArg Prod.fst h) (congrArg Prod.snd h)
      rfl
  simpa only [card_sigma,card_product,card_range,card_univ] using bound

theorem joint_cutoff (t : Tree I) (pool : Finset (Finset I)) (a : ℕ)
    (large : ∀ S ∈ pool, a ≤ (t.joint S).card) :
    pool.card * a ≤ t.leaves * Fintype.card (I → Bool) := by
  calc
    _ = ∑ _ ∈ pool, a := by simp
    _ ≤ ∑ S ∈ pool, (t.joint S).card := sum_le_sum large
    _ ≤ _ := t.joint_total pool

theorem joint_width (t : Tree I) (S : Finset I) :
    2^S.card * (t.joint S).card ≤ t.leaves * Fintype.card (I → Bool) := by
  classical
  rw [← card_powerset]
  refine t.joint_cutoff _ _ ?_
  intro R hr
  refine card_le_card ?_
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,fun i hi =>
    (mem_filter.mp hx).2 i ((mem_powerset.mp hr) hi)⟩

/-- Leave the denominator equal to the number of input words. -/
noncomputable def necessary (f : (I → Bool) → Bool) (S : Finset I) : ℕ :=
  sInf {n | ∃ t : Tree I, (∀ x, t.eval x = f x) ∧ (t.joint S).card = n}

theorem necessary_le (t : Tree I) (f : (I → Bool) → Bool)
    (ok : ∀ x, t.eval x = f x) (S : Finset I) :
    necessary f S ≤ (t.joint S).card :=
  Nat.sInf_le ⟨t,ok,rfl⟩

theorem necessary_achieved (t : Tree I) (f : (I → Bool) → Bool)
    (ok : ∀ x, t.eval x = f x) (S : Finset I) :
    ∃ u : Tree I, (∀ x, u.eval x = f x) ∧ (u.joint S).card = necessary f S := by
  let A := {n | ∃ u : Tree I, (∀ x, u.eval x = f x) ∧ (u.joint S).card = n}
  exact Nat.sInf_mem (show A.Nonempty from ⟨_,t,ok,rfl⟩)

theorem necessary_anti (t : Tree I) (f : (I → Bool) → Bool)
    (ok : ∀ x, t.eval x = f x) {S R : Finset I} (h : S ⊆ R) :
    necessary f R ≤ necessary f S := by
  classical
  obtain ⟨u,ok',hu⟩ := t.necessary_achieved f ok S
  rw [← hu]
  refine (u.necessary_le f ok' R).trans (card_le_card ?_)
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,fun i hi => (mem_filter.mp hx).2 i (h hi)⟩

theorem necessary_total (t : Tree I) (f : (I → Bool) → Bool)
    (ok : ∀ x, t.eval x = f x) :
    (∑ S : Finset I, necessary f S) ≤ t.leaves * Fintype.card (I → Bool) :=
  (sum_le_sum (fun S _ => t.necessary_le f ok S)).trans (t.joint_total univ)

end CubeTree.Tree
