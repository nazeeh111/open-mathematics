import Direct.Flow
import Direct.RuleAttach

/-! Canonical patterns and the sum of all discounts needed to reach
a prime. Even the empty prime is included. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Flow

set_option maxHeartbeats 1800000

variable {I : Type} [DecidableEq I] {P T U S : Finset I} {x y z : Input I}
  {H : ℝ} {f : Fn I} {u : Pattern I}

def width (p : Pattern I) := p.1.card
def initial (I : Type) : Pattern I := (∅,fun _ => false)
def advance (p : Pattern I) (T : Finset I) (y : Input I) :=
  record (p.1 ∪ T) (fixBits p.1 p.2 y)
def cone (P : Finset I) (x : Input I) := P.powerset.image (fun T => record T x)

theorem below (p : Pattern I) (P : Finset I) (x : Input I) :
    p ∈ cone P x ↔ ∃ T ⊆ P, record T x = p := by
  simp only [cone,mem_image,mem_powerset]

theorem initial_in (P : Finset I) (x : Input I) : initial I ∈ cone P x := by
  refine (below _ _ _).mpr ⟨∅,empty_subset _,?_⟩
  simp [record,initial,trim,funext_iff,fixBits]

theorem cone_power (P : Finset I) (x : Input I) (H : ℝ) :
    ∑ y ∈ cone P x, H^(width y) = (H+1)^P.card := by
  have inj : Set.InjOn (fun T => record T x) (↑P.powerset : Set (Finset I)) :=
    fun _ _ _ _ e => congrArg Prod.fst e
  rw [cone,sum_image inj]
  simpa only [width,record,prod_const,prod_const_one,mul_one,one_pow] using
    (Finset.prod_add (fun _ => H) (fun _ => 1) P).symm

theorem canonical_record (S : Finset I) (x : Input I) : (record S x).2 = trim S (record S x).2 := by
  funext i
  by_cases h : i ∈ S <;> simp [record,trim,fixBits,h]

theorem grow_in (sub : T ⊆ P) (part : agrees (P \ T) x U y) :
    advance (record T x) U y ∈ cone P x := by
  have h := join_agree (P := P) (x := x)
    (show agrees P x T (trim T x) from ⟨sub,fun i hi => (agree_trim _ _ _ hi).symm⟩) part
  apply (below _ _ _).mpr
  refine ⟨T ∪ U,h.1,?_⟩
  exact canonical (record (T ∪ U) x) (fixBits T (trim T x) y) (canonical_record _ _)
    (fun i hi => (h.2 i hi).symm.trans (agree_trim (T ∪ U) x i hi).symm)

theorem not_flat (p : Prime f P x) (sub : T ⊆ P)
    (ne : record T x ≠ record P x) : ¬Flat (pin T (trim T x) f) := by
  intro flat
  have e := (down_many p sub (fun i hi => (agree_trim T x i hi).symm)).empty flat
  have small : P ⊆ T := sdiff_eq_empty_iff_subset.mp e
  exact ne (by rw [Subset.antisymm sub small])

variable [Fintype I]

theorem width_advance (p : Pattern I) (t : ok (univ \ p.1) 1 9 U) (y : Input I) :
    width (advance p U y) = width p + U.card := by
  have dis : Disjoint p.1 U :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp (t.1 b)).2 a
  exact card_union_of_disjoint dis

theorem fresh (p : Pattern I) (t : ok (univ \ p.1) 1 9 U) (y : Input I) :
    width p < width (advance p U y) ∧ width (advance p U y) ≤ width p+9 ∧
    (advance p U y).2 = trim (advance p U y).1 (advance p U y).2 ∧
    agrees (advance p U y).1 (advance p U y).2 p.1 p.2 := by
  rw [width_advance p t y]
  obtain ⟨_,lo,hi⟩ := t
  refine ⟨by omega,by omega,canonical_record _ _,subset_union_left,?_⟩
  intro i hi
  exact (agree_trim _ _ i (mem_union.mpr (Or.inl hi))).trans (if_pos hi)

theorem data_pinned (f : Fn I) (p : Pattern I) :
    Uses (univ \ p.1) (pin p.1 p.2 f) := by
  have all : Uses univ f := by
    intro x y e
    rw [show x = y by funext i; exact e i (mem_univ _)]
  exact all.fix p.1 p.2

end Direct.Primes.Flow
