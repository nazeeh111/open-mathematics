import Direct.StablePrefix

/-! Total influence in each subproblem after a short initial tree. -/

open Finset UniformBarrier Direct.Oracle Direct.Primes Direct.Primes.Depth
open scoped Classical
noncomputable section
namespace Direct.Stability
set_option maxHeartbeats 1900000

variable {I : Type} [DecidableEq I] [Fintype I] {f : Fn I} {d a : ℕ}

def weight (A : Finset I) (f : Fn I) := ∑ j ∈ A, edges f j

def tailGood (d bound : ℕ) : ℕ → Fn I → Prop
  | 0, f => Realized d f ∧ d*Fintype.card (Input I) ≤ mass f + bound
  | a+1, f => ∃ i, ∀ v, tailGood d bound a (step f i v)

omit [DecidableEq I] in
theorem all_inputs (f : Fn I) : Uses univ f := by
  intro x y h
  have e : x = y := funext fun j => h j (mem_univ _)
  rw [e]

theorem weight_split {i : I} {A : Finset I} (off : i ∉ A) (f : Fn I) :
    weight A (step f i false) + weight A (step f i true) = 2 * weight A f := by
  unfold weight
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  have ne : j ≠ i := fun h => off (h ▸ hj)
  have h := split_mass f (f ∘ turn j) i
  rw [step_flip _ _ ne,step_flip _ _ ne] at h
  exact h

/-- A single exceptional set (the variables above the cut) works
for every choice of coordinates counted below the cut. -/
theorem tails (fit : d+a ≤ Fintype.card I) (real : Realized (d+a) f) :
    ∃ S : Finset I, S.card+1 ≤ 2^a ∧
      ∀ A : Finset I, Disjoint A S →
      weight A f ≤ d*Fintype.card (Input I) ∧
      ∀ b, d*Fintype.card (Input I) ≤ weight A f + b →
        tailGood d (2^a*b) a f := by
  induction a generalizing f with
  | zero =>
    rw [Nat.add_zero] at fit real
    have room : d ≤ (univ : Finset I).card := by simpa using fit
    obtain ⟨_,_,_,_,_,cost⟩ := stable room (all_inputs f) real
    refine ⟨∅,by simp,?_⟩
    intro A _
    have le : weight A f ≤ mass f :=
      Finset.sum_le_sum_of_subset (subset_univ A)
    refine ⟨by omega,?_⟩
    intro b gap
    rw [tailGood,pow_zero,one_mul]
    exact ⟨real,by omega⟩
  | succ a ih =>
    rw [Nat.add_succ] at fit real
    have room : d+a+1 ≤ (univ : Finset I).card := by simpa using fit
    obtain ⟨i,_,each⟩ := pick room (all_inputs f) real
    have fit' : d+a ≤ Fintype.card I := by omega
    obtain ⟨L,ls,lc⟩ := ih fit' (each false)
    obtain ⟨R,rs,rc⟩ := ih fit' (each true)
    refine ⟨insert i (L ∪ R),?_,?_⟩
    · have h := card_union_le L R
      have q := card_insert_le i (L ∪ R)
      rw [pow_succ]
      omega
    intro A dis
    have no := disjoint_left.mp dis
    have off : i ∉ A := fun ha => no ha (mem_insert_self _ _)
    obtain ⟨left,lp⟩ := lc A (disjoint_left.mpr fun j ha h =>
      no ha (mem_insert_of_mem (mem_union_left _ h)))
    obtain ⟨right,rp⟩ := rc A (disjoint_left.mpr fun j ha h =>
      no ha (mem_insert_of_mem (mem_union_right _ h)))
    have wt := weight_split off f
    refine ⟨by omega,?_⟩
    intro b gap
    rw [tailGood,pow_succ,mul_assoc]
    refine ⟨i,?_⟩
    intro v
    cases v
    · exact lp _ (by omega)
    exact rp _ (by omega)

theorem minimum (fit : d+a ≤ Fintype.card I) (real : Realized (d+a) f)
    (A : Finset I) (m b : ℕ) (low : ∀ i ∈ A, m ≤ edges f i)
    (almost : d*Fintype.card (Input I) ≤ (A.card+1-2^a)*m + b) :
    tailGood d (2^a*b) a f := by
  obtain ⟨S,size,below⟩ := tails fit real
  have le : A.card+1-2^a ≤ (A \ S).card := by
    have parts := card_sdiff_add_card_inter A S
    have incl : (A ∩ S).card ≤ S.card := card_le_card inter_subset_right
    omega
  have wt : (A.card+1-2^a)*m ≤ weight (A \ S) f := by
    calc
      _ ≤ (A \ S).card*m := Nat.mul_le_mul_right _ le
      _ = ∑ _j ∈ A \ S, m := by simp
      _ ≤ _ := sum_le_sum fun j hj => low j (mem_sdiff.mp hj).1
  exact (below (A \ S) (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)).2 b (by omega)

end Direct.Stability
