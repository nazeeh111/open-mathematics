import Prophet58.CoinExchange
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-! Hoeffding's reduction at fixed total success probability.
Among all maximizing parameters take a maximizer of the sum of squares. -/
namespace Prophet58.Coin
noncomputable section
open Finset Set

variable {ι : Type}

def admissible (s : Finset ι) (m : ℝ) :=
  {p : ι → ℝ | (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ s.sum p = m}

theorem compact (s : Finset ι) (m : ℝ) : IsCompact (admissible s m) := by
  have e : admissible s m =
      Set.Icc (0 : ι → ℝ) 1 ∩ {p : ι → ℝ | s.sum p = m} := by
    ext p
    constructor
    · rintro ⟨h,r⟩
      exact ⟨⟨fun i => (h i).1,fun i => (h i).2⟩,r⟩
    · rintro ⟨⟨a,b⟩,r⟩
      exact ⟨fun i => ⟨a i,b i⟩,r⟩
  rw [e]
  have q : Continuous (fun p : ι → ℝ => s.sum p) :=
    continuous_finset_sum _ (fun i _ => continuous_apply i)
  exact isCompact_Icc.inter_right (isClosed_eq q continuous_const)

theorem continuous_expect (s : Finset ι) (h : ℕ → ℝ) :
    Continuous (fun p : ι → ℝ => expect h (coins s p)) := by
  classical
  induction s using Finset.induction_on generalizing h with
  | empty =>
    have e (p : ι → ℝ) : coins (∅ : Finset ι) p = 1 := by simp [coins]
    simp only [e]
    exact continuous_const
  | @insert i s hi ih =>
    have a := continuous_apply (π := fun _ : ι => ℝ) i
    simp only [coins,prod_insert hi,on_trial]
    exact ((continuous_const.sub a).mul (ih h)).add
      (a.mul (ih (fun j => h (j+1))))

def optimal (s : Finset ι) (m : ℝ) (h : ℕ → ℝ) (p : ι → ℝ) :=
  p ∈ admissible s m ∧ ∀ q ∈ admissible s m,
    expect h (coins s q) ≤ expect h (coins s p) ∧
    (expect h (coins s q) = expect h (coins s p) → costSq s q ≤ costSq s p)

theorem optimum (s : Finset ι) (h : ℕ → ℝ) {p : ι → ℝ} {m : ℝ}
    (v : p ∈ admissible s m) : ∃ q, optimal s m h q := by
  let F := fun p : ι → ℝ => expect h (coins s p)
  have a : Continuous F := continuous_expect s h
  obtain ⟨u,hu,hm⟩ := (compact s m).exists_isMaxOn ⟨p,v⟩ a.continuousOn
  have b : Continuous (costSq s) :=
    continuous_finset_sum _ (fun i _ => (continuous_apply i).pow 2)
  have t : IsCompact (admissible s m ∩ {q | F q = F u}) :=
    (compact s m).inter_right (isClosed_eq a continuous_const)
  obtain ⟨q,hq,hb⟩ := t.exists_isMaxOn ⟨u,hu,rfl⟩ b.continuousOn
  refine ⟨q,hq.1,fun z hz => ⟨(hm hz).trans_eq hq.2.symm,?_⟩⟩
  intro e
  exact hb (show z ∈ admissible s m ∩ {q | F q = F u} from ⟨hz,e.trans hq.2⟩)

variable {s : Finset ι} {m : ℝ} {h : ℕ → ℝ} {p : ι → ℝ} {i j : ι}

theorem no_pair (H : optimal s m h p) (hi : i ∈ s) (hj : j ∈ s)
    (a : 0 < p i) (b : p j < 1) (e : p i < p j) : False := by
  classical
  have ne : j ≠ i := fun he => (e.ne (congrArg p he.symm))
  let c := contrast h (coins ((s.erase i).erase j) p)
  let u := (p i+p j)/2
  have lo : 0 ≤ u := by dsimp [u];linarith only [e,a]
  have up : u ≤ 1 := by dsimp [u];linarith only [e,b]
  obtain ⟨s1,_,e1⟩ := exchange hi hj ne p h
    (show u+u=p i+p j by dsimp [u];ring)
  have t := (H.2 _ ⟨exchange_bounds p H.1.1 i j lo up lo up,s1.trans H.1.2⟩).1
  have v : 0 < u*u-p i*p j := by
    have z := sq_pos_of_pos (sub_pos.mpr e)
    dsimp [u]
    linarith only [z]
  have cc : c ≤ 0 := le_of_mul_le_mul_left
    (show (u*u-p i*p j)*c ≤ (u*u-p i*p j)*0 by
      rw [mul_zero]
      exact e1.ge.trans (sub_nonpos.mpr t)) v
  let d := min (p i) (1-p j)
  have pos : 0 < d := lt_min a (sub_pos.mpr b)
  have x : 0 ≤ p i-d := sub_nonneg.mpr (min_le_left _ _)
  have y : p j+d ≤ 1 := by linarith only [show d ≤ 1-p j from min_le_right _ _]
  obtain ⟨s2,f,e2⟩ := exchange hi hj ne p h
    (show (p i-d)+(p j+d) = p i+p j by ring)
  obtain ⟨g,w⟩ := H.2 _ ⟨exchange_bounds p H.1.1 i j x
    (by linarith only [b,e,pos]) (by linarith only [pos,e,a]) y,s2.trans H.1.2⟩
  have z : (p i-d)*(p j+d)-p i*p j < 0 := by
    have r := mul_pos pos (sub_pos.mpr e)
    linarith only [r,sq_nonneg d]
  have k := (mul_nonneg_of_nonpos_of_nonpos z.le cc).trans e2.ge
  have j := w (le_antisymm g (sub_nonneg.mp k))
  linarith only [j,z,f]

theorem flat (H : optimal s m h p) : ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
    ∀ i ∈ s, p i = 0 ∨ p i = 1 ∨ p i = a := by
  by_cases t : ∃ i ∈ s, 0 < p i ∧ p i < 1
  · obtain ⟨i,hi,x,y⟩ := t
    refine ⟨p i,x.le,y,fun j hj => ?_⟩
    rcases (H.1.1 j).1.eq_or_lt with h | l
    · exact Or.inl h.symm
    rcases (H.1.1 j).2.eq_or_lt with h | u
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr (le_antisymm (le_of_not_gt (no_pair H hi hj x u))
      (le_of_not_gt (no_pair H hj hi l y))))
  · refine ⟨0,le_rfl,zero_lt_one,fun j hj => ?_⟩
    rcases (H.1.1 j).1.eq_or_lt with h | l
    · exact Or.inl h.symm
    exact Or.inr (Or.inl ((H.1.1 j).2.eq_or_lt.resolve_right
      (fun u => t ⟨j,hj,l,u⟩)))

end
end Prophet58.Coin
