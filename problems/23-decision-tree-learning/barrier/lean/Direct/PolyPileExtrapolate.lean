import Direct.PolyPileCount
import Direct.PolyFlip
import Direct.BandPolynomial
import Mathlib.Algebra.Order.Ring.Abs

/-!
## Extrapolation from a weighted ball

View the piles as Boolean selectors. The coefficient indexed by a selector set
Q is the alternating sum of values on subsets of Q. For |Q| ≤ d those values
are bounded by the hypothesis on the ball. For |Q| > d the coefficient is zero
because each monomial of the original polynomial misses some selected pile.

The proof uses finite Boolean inversion and works for empty sets of changes.
-/

open Finset
open Direct.Band (cf inversion)
open Direct.PolyFlip (DegreeLE piles_zero)
namespace Direct.PolyPile

variable {J : Type} {P Q : Finset J} {L M : ℝ} {d : ℕ}

/-- Taking absolute values in the alternating sum costs at most one copy
of L for each subset of Q. -/
theorem coefficient_bound (f : Finset J → ℝ) (small : ∀ Z ⊆ Q, |f Z| ≤ L) :
    |cf f Q| ≤ L * (2:ℝ)^Q.card := by
  unfold cf
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _Z ∈ Q.powerset, L := by
      refine sum_le_sum ?_
      intro Z hZ
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact small Z (mem_powerset.mp hZ)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_comm]

/-- Group all relevant coefficients by their support size. -/
theorem count_subsets (P : Finset J) (d : ℕ) :
    (∑ Q ∈ P.powerset.filter (fun Q => Q.card ≤ d), (2:ℕ)^Q.card) = volume P.card d := by
  classical
  have e : P.powerset.filter (fun Q => Q.card ≤ d) =
      (range (d+1)).biUnion (fun r => powersetCard r P) := by
    ext Q
    simp only [mem_filter,mem_powerset,mem_biUnion,mem_range,mem_powersetCard]
    exact ⟨fun ⟨sub,le⟩ => ⟨Q.card,Nat.lt_succ_of_le le,sub,rfl⟩,
      fun ⟨r,lt,sub,eq⟩ => ⟨sub,by omega⟩⟩
  have sep : ((range (d+1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun r => powersetCard r P) := by
    intro r _ s _ ne
    apply disjoint_left.mpr
    intro Q hr hs
    exact ne ((mem_powersetCard.mp hr).2.symm.trans (mem_powersetCard.mp hs).2)
  rw [e,sum_biUnion sep,volume]
  refine sum_congr rfl ?_
  intro r _
  calc
    _ = ∑ _Q ∈ powersetCard r P, (2:ℕ)^r := by
      refine sum_congr rfl ?_
      intro Q hQ
      rw [(mem_powersetCard.mp hQ).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_powersetCard]

/-- Finite Boolean extrapolation from values on sets of size at most d.
Only coefficients supported in P matter. -/
theorem extrapolate (f : Finset J → ℝ)
    (high : ∀ Q ⊆ P, d < Q.card → cf f Q = 0)
    (small : ∀ Z ⊆ P, Z.card ≤ d → |f Z| ≤ L) :
    |f P| ≤ L * volume P.card d := by
  classical
  have cut : (∑ Q ∈ P.powerset.filter (fun Q => Q.card ≤ d), cf f Q) = f P := by
    rw [← inversion f P]
    refine sum_subset (filter_subset _ _) ?_
    intro Q hQ miss
    exact high Q (mem_powerset.mp hQ) (lt_of_not_ge fun h => miss (mem_filter.mpr ⟨hQ,h⟩))
  rw [← cut]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ Q ∈ P.powerset.filter (fun Q => Q.card ≤ d), L * (2:ℝ)^Q.card := by
      refine sum_le_sum ?_
      intro Q hQ
      obtain ⟨sub,le⟩ := mem_filter.mp hQ
      exact coefficient_bound f fun Z hZ =>
        small Z (hZ.trans (mem_powerset.mp sub)) ((card_le_card hZ).trans le)
    _ = _ := by
      rw [← mul_sum,← count_subsets,Nat.cast_sum]
      simp

variable {I : Type} [DecidableEq I] {S : Finset I} {w : I → ℝ}
  {p : (I → Bool) → ℝ} {y : I → Bool}

/-- Freeze the heavy coordinates at y. A degree-d polynomial bounded by 2
on the ball of weight strictly less than 1 stays bounded throughout this slice.
Here S lists free coordinates, and D lists the coordinates to be replaced. -/
theorem bounded_slice (hd : 1 ≤ d) (hM : 10 ≤ M) (hp : DegreeLE d p)
    (hw : ∀ i ∈ S, 0 ≤ w i) (budget : ∑ i ∈ S, w i ≤ M)
    (ball : ∀ D ⊆ S, (∑ i ∈ D, w i) < 1 →
      ∀ z : I → Bool, |p (fun i => if i ∈ D then z i else y i)| ≤ 2)
    (D : Finset I) (hD : D ⊆ S \ heavy S w d) (z : I → Bool) :
    |p (fun i => if i ∈ D then z i else y i)| ≤ 2 * (12*M)^d := by
  obtain ⟨P,cover,sep,_,_,count,light⟩ := (weighted_piles hd hM hw budget).2 D hD
  let f (Z : Finset (Finset I)) := p (fun i => if i ∈ Z.biUnion id then z i else y i)
  have high : ∀ Q ⊆ P, d < Q.card → cf f Q = 0 :=
    fun _ hQ large => piles_zero hp sep hQ large y z
  have small : ∀ Z ⊆ P, Z.card ≤ d → |f Z| ≤ 2 := by
    intro Z hZ le
    have sub : Z.biUnion id ⊆ S := by
      intro i hi
      obtain ⟨C,hC,hit⟩ := mem_biUnion.mp hi
      have changed : i ∈ D := by
        rw [← cover]
        exact mem_biUnion.mpr ⟨C,hZ hC,hit⟩
      exact (mem_sdiff.mp (hD changed)).1
    exact ball _ sub (light Z hZ le) z
  have bound := (extrapolate f high small).trans
    (mul_le_mul_of_nonneg_left (volume_bound hM count) (by norm_num))
  simpa only [f,cover] using bound

end Direct.PolyPile
