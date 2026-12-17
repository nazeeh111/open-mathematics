import Direct.PrimeOrigin

/-! Minimum sizes of missing sets in the original expansion and
after fixing one inactive and one active bit. The latter quantities
satisfy the splitting inequality by taking a third difference. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes

set_option maxHeartbeats 1300000
variable {I : Type} [DecidableEq I] {f : Fn I} {B U : Finset I}
    {i j k : I} {x y o : Input I}

structure Pick (B : Finset I) (condition : Finset I → Prop) where
  set : Finset I
  sub : set ⊆ B
  least : ∀ V ⊆ B, condition V → set.card ≤ V.card
  yes : set.card < B.card → condition set

def pick (B : Finset I) (condition : Finset I → Prop) : Pick B condition := by
  let A := B.powerset.filter condition
  have has : Nonempty (Pick B condition) := by
    by_cases h : A.Nonempty
    · obtain ⟨T,mem,m⟩ := exists_min_image A card h
      have u := mem_filter.mp mem
      exact ⟨T,mem_powerset.mp u.1,fun V sub hit =>
        m V (mem_filter.mpr ⟨mem_powerset.mpr sub,hit⟩),fun _ => u.2⟩
    exact ⟨B,Subset.refl _,fun V sub hit =>
      (h ⟨V,mem_filter.mpr ⟨mem_powerset.mpr sub,hit⟩⟩).elim,fun l => (lt_irrefl _ l).elim⟩
  exact Classical.choice has

variable (f B o)

def occurs (U : Finset I) := ∃ y, coeff f B o U y = true
def single (i : I) := pick B (fun U => i ∈ U ∧ occurs f B o U)
def pair (i j : I) := pick B (fun U => i ∈ U ∧ j ∈ U ∧ occurs f B (turn j o) U)
def rank (i : I) := (single f B o i).set.card
def loss (i j : I) :=
  if i ∈ B ∧ j ∈ B then (pair f B o i j).set.card else 0

theorem rank_le (i : I) : rank f B o i ≤ B.card := card_le_card (single f B o i).sub

theorem loss_le (i j : I) : loss f B o i j ≤ B.card := by
  unfold loss
  split
  · exact card_le_card (pair f B o i j).sub
  exact Nat.zero_le _

theorem rank_pos (hi : i ∈ B) : 0 < rank f B o i := by
  by_cases h : rank f B o i < B.card
  · exact card_pos.mpr ⟨i,((single f B o i).yes h).1⟩
  have p := card_pos.mpr (show B.Nonempty from ⟨_,hi⟩)
  omega

variable {f B o}

theorem single_upper (sub : U ⊆ B) (hi : i ∈ U) (hit : occurs f B o U) :
    rank f B o i ≤ U.card := (single f B o i).least U sub ⟨hi,hit⟩

theorem pair_upper (sub : U ⊆ B) (hi : i ∈ U) (hj : j ∈ U)
    (hit : occurs f B (turn j o) U) : loss f B o i j ≤ U.card := by
  rw [loss,if_pos (And.intro (sub hi) (sub hj))]
  exact (pair f B o i j).least U sub ⟨hi,hj,hit⟩

theorem shrink (sub : U ⊆ B) (hj : j ∈ U) (hit : occurs f B (turn j o) U) :
    occurs f B o U ∨ occurs f B o (U.erase j) := by
  obtain ⟨y,yes⟩ := hit
  rw [coeff_step hj sub] at yes
  by_cases h : coeff f B o U y = true
  · exact Or.inl ⟨y,h⟩
  exact Or.inr ⟨y,by simpa [h] using yes⟩

theorem switched_upper (sub : U ⊆ B) (hi : i ∈ U) (hj : j ∈ U)
    (differs : i ≠ j) (hit : occurs f B (turn j o) U) : rank f B o i ≤ U.card := by
  rcases shrink sub hj hit with h|h
  · exact single_upper sub hi h
  exact (single_upper ((erase_subset _ _).trans sub) (mem_erase.mpr ⟨differs,hi⟩) h).trans
    (card_le_card (erase_subset _ _))

theorem rise (f : Fn I) (B : Finset I) (o : Input I)
    (jump : rank f B o i+2 ≤ rank f B o j) : loss f B o i j ≤ rank f B o i+1 := by
  by_cases both : i ∈ B ∧ j ∈ B
  case neg => simp [loss,both]
  let U := (single f B o i).set
  have sub : U ⊆ B := (single f B o i).sub
  have upper := rank_le f B o j
  have small : rank f B o i < B.card := by omega
  obtain ⟨hi,y,h⟩ := (single f B o i).yes small
  have out : j ∉ U := by
    intro mem
    have e : rank f B o j ≤ rank f B o i := single_upper sub mem ⟨y,h⟩
    omega
  have ext := insert_subset both.2 sub
  have size : (insert j U).card = rank f B o i+1 := card_insert_of_not_mem out
  have zero : coeff f B o (insert j U) y = false := by
    by_contra! neg
    have e := single_upper ext (mem_insert_self _ _)
      (show occurs f B o (insert j U) from ⟨y,by simpa using neg⟩)
    omega
  refine (pair_upper ext (mem_insert_of_mem hi) (mem_insert_self j U)
    (f := f) (o := o) ⟨y,?_⟩).trans_eq size
  rw [coeff_step (mem_insert_self _ _) ext,zero,erase_insert out]
  simpa only [Bool.false_xor] using h

theorem commute_turn (i j : I) (x : Input I) : turn i (turn j x) = turn j (turn i x) := by
  funext k
  by_cases h : k = i <;> by_cases g : k = j <;> simp [turn,h,g] <;> simp_all

theorem split_loss (f : Fn I) (B : Finset I) (o : Input I) (ne : i ≠ k) :
    min (loss f B o i j) (loss f B o j k) ≤ loss f B o i k + 1 := by
  by_cases a : i = j
  · subst j; omega
  by_cases b : j = k
  · subst j; omega
  by_cases ends : i ∈ B ∧ k ∈ B
  case neg =>
    unfold loss
    split_ifs <;> simp_all
  by_cases middle : j ∈ B
  case neg => simp [loss,middle]
  let U := (pair f B o i k).set
  have val : loss f B o i k = U.card := if_pos ends
  have sub : U ⊆ B := (pair f B o i k).sub
  by_cases small : U.card < B.card
  case neg =>
    have x := loss_le f B o i j
    omega
  obtain ⟨hi,hk,y,h⟩ := (pair f B o i k).yes small
  by_cases mem : j ∈ U
  · have e := pair_upper sub mem hk (show occurs f B (turn k o) U from ⟨y,h⟩)
    omega
  let W := insert j U
  have ext : W ⊆ B := insert_subset middle sub
  have size : W.card = U.card+1 := card_insert_of_not_mem mem
  have hj : j ∈ W := mem_insert_self j U
  have kw : k ∈ W := mem_insert_of_mem hk
  have iw : i ∈ W := mem_insert_of_mem hi
  by_cases h' : coeff f B (turn k o) W y = true
  · have e := pair_upper ext hj kw (show occurs f B (turn k o) W from ⟨y,h'⟩)
    omega
  have both : occurs f B (turn k (turn j o)) W := by
    refine ⟨y,?_⟩
    have z : W.erase j = U := erase_insert mem
    rw [commute_turn k j,coeff_step hj ext,z]
    change coeff f B (turn k o) U y = true at h
    simp [h,h']
  rcases shrink ext kw both with u|u
  · have e := pair_upper ext iw hj u
    omega
  have e := pair_upper ((erase_subset _ _).trans ext) (mem_erase.mpr ⟨ne,iw⟩)
    (mem_erase.mpr ⟨b,hj⟩) u
  have g : (W.erase k).card ≤ W.card := card_le_card (erase_subset _ _)
  omega

end Direct.Primes
