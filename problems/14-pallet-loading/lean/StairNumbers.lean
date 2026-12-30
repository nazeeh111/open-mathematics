import StairProjection

/-! Each orientation uses at least two records on the sharp
frontier. When four records suffice, each of the two vertical
records must have d occurrences. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Stairs Finset Projection

variable {d g q e m : ℕ} {R : Fin m → Run}

def Sharp (d g q e : ℕ) (R : Fin m → Run) :=
  check (width d g) (board d g) (short d g) (long d g)
    (horizontal d g q e) (vertical d q e) R=true

theorem Sharp.good (ok : Sharp d g q e R) (i : Fin m) :
    (R i).check (width d g) (board d g) (short d g) (long d g)=true := by
  rw [Sharp,check,decide_eq_true_eq] at ok
  exact ok.2.2.1 i

def castBand (d g : ℕ) (R : Fin m → Run) :=
  Stairs.band (short d g) (long d g) d ∘ expand R (long d g)

theorem Sharp.trace (ok : Sharp d g q e R) (p : Parameters d g q e) :
    Trace (columns d g) d d (d-1) (horizontal d g q e) (vertical d q e)
      (group (expand R (long d g)) false) (group (expand R (long d g)) true)
      (castBand d g R) :=
  Projection.trace (Scale.ha _ _) (Scale.hb _ _) p.toScale.left p.toScale.right (arrange ok)

theorem Sharp.numbers (ok : Sharp d g q e R) (p : Parameters d g q e) :
    d+2≤∑ i ∈ side R false, (R i).times ∧ 2*d≤∑ i ∈ side R true, (R i).times := by
  have changes := p.threshold.changes (ok.trace p)
  rw [← group_card R (long d g) false,← group_card R (long d g) true]
  exact ⟨changes.horizontal p.toScale.hd,changes.vertical p.toScale.hd⟩

theorem Sharp.cap (ok : Sharp d g q e R) (p : Parameters d g q e) (i : Fin m) :
    (R i).times+(if (R i).turned then 1 else 0)≤d+1 := by
  have ab : short d g<long d g := by have s := p.toScale.shift; have := p.positive; omega
  exact capacity (Scale.ha _ _) ab (ok.good i)

theorem Sharp.records (ok : Sharp d g q e R) (p : Parameters d g q e) :
    2≤(side R false).card ∧ 2≤(side R true).card ∧
      (side R false).card+(side R true).card=m := by
  obtain ⟨x,y⟩ := ok.numbers p
  have at_least {t : Bool} {c : ℕ} (small : c<∑ i ∈ side R t, (R i).times)
      (each : ∀ i ∈ side R t, (R i).times≤c) : 2≤(side R t).card := by
    have b : (∑ i ∈ side R t, (R i).times)≤∑ _ ∈ side R t, c := sum_le_sum each
    rw [sum_const,smul_eq_mul] at b
    apply le_of_not_gt
    intro bad
    have := Nat.mul_le_mul_right c (show (side R t).card≤1 by omega)
    omega
  refine ⟨at_least (c:=d+1) x ?_,at_least (c:=d) (by have := p.large; omega) ?_,?_⟩
  · intro i _
    have := ok.cap p i
    omega
  · intro i hi
    have b := ok.cap p i
    rw [(mem_filter.mp hi).2,if_pos rfl] at b
    omega
  · have dis : Disjoint (side R false) (side R true) := by
      rw [disjoint_left]
      intro i f g
      exact Bool.false_ne_true ((mem_filter.mp f).2.symm.trans (mem_filter.mp g).2)
    have sub : side R false ∪ side R true=univ := by
      ext i
      cases e : (R i).turned <;> simp [side,e]
    rw [← card_union_of_disjoint dis,sub,card_univ,Fintype.card_fin]

theorem at_least_four (p : Parameters d g q e) (ok : Sharp d g q e R) : 4≤m := by
  obtain ⟨_,_,_⟩ := ok.records p
  omega

theorem Sharp.tight (ok : Sharp d g q e R) (p : Parameters d g q e) (low : m≤4) :
    (side R false).card=2 ∧ (side R true).card=2 ∧
    (group (expand R (long d g)) true).card=2*d := by
  obtain ⟨x,y,z⟩ := ok.records p
  have h : (side R true).card=2 := by omega
  refine ⟨by omega,h,?_⟩
  rw [group_card]
  refine le_antisymm ?_ (ok.numbers p).2
  have b : (∑ i ∈ side R true, (R i).times)≤∑ _ ∈ side R true, d := by
    apply sum_le_sum
    intro i hi
    have l := ok.cap p i
    rw [(mem_filter.mp hi).2,if_pos rfl] at l
    omega
  rwa [sum_const,smul_eq_mul,h] at b

#print axioms Sharp.numbers
#print axioms Sharp.records
#print axioms Sharp.tight
#print axioms at_least_four
end PalletLoading.Support.Sampling.Profile.Runs
