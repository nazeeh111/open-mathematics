import Direct.OracleTree

/-! A packing is a sequence of pairwise disjoint blocks, each of which
can change the value at the same base point. The bound is required
only at points with a specified output bit. The learner need not know
which bit is bounded. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Oracle

variable {I : Type} [DecidableEq I] {f : Fn I}
variable {side : Bool} {b d : ℕ} {S A : Finset I} {x : Input I}

inductive Packing (f : Fn I) (x : Input I) : Finset I → ℕ → Prop
  | empty (A : Finset I) : Packing f x A 0
  | step {A T : Finset I} {k : ℕ} : T ⊆ A → Moves f T x → Packing f x (A \ T) k →
      Packing f x A (k+1)

theorem unpin (y : Input I) (pack : Packing (pin S y f) x A b) :
    Packing f (fixBits S y x) (A \ S) b := by
  induction pack with
  | empty => exact .empty _
  | @step B T k sub move _ ih =>
    apply Packing.step (T := T \ S)
    · exact fun i hi => mem_sdiff.mpr ⟨sub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
    · obtain ⟨z,hz,ne⟩ := move
      refine ⟨fixBits S y z,?_,ne⟩
      intro j hj
      by_cases hs : j ∈ S
      · simp [fixBits,hs]
      have ht : j ∉ T := fun h => hj (mem_sdiff.mpr ⟨h,hs⟩)
      simp [fixBits,hs,hz j ht]
    · have e : (B \ T) \ S = (B \ S) \ (T \ S) := by
        ext j
        by_cases hj : j ∈ S <;> simp [hj]
      rw [← e]
      exact ih

theorem pack_le (pack : Packing f x A b)
    (cert : ∀ y, Agrees S y x → f y = f x) : b ≤ (S ∩ A).card := by
  induction pack with
  | empty => exact Nat.zero_le _
  | @step B T k sub move _ ih =>
    have inter : (S ∩ T).Nonempty := by
      by_contra no
      obtain ⟨y,hy,ne⟩ := move
      exact ne (cert y (fun j hj => hy j (fun hj' => no ⟨_,mem_inter.mpr ⟨hj,hj'⟩⟩)))
    obtain ⟨i,hi⟩ := inter
    obtain ⟨hS,hT⟩ := mem_inter.mp hi
    have lt : S ∩ (B \ T) ⊂ S ∩ B := by
      refine ⟨?_,fun h => (mem_sdiff.mp (mem_inter.mp (h (mem_inter.mpr ⟨hS,sub hT⟩))).2).2 hT⟩
      exact fun j hj => mem_inter.mpr ⟨(mem_inter.mp hj).1,(mem_sdiff.mp (mem_inter.mp hj).2).1⟩
    exact Nat.succ_le_of_lt (ih.trans_lt (card_lt_card lt))

variable [Fintype I]

def Bounded (b : ℕ) (side : Bool) (f : Fn I) : Prop :=
  ∀ x, f x = side → ∀ k, Packing f x univ k → k ≤ b

theorem no_move (cap : Bounded 0 side f) : ∀ x y, f x = f y := by
  have eq : ∀ a, f a = side → ∀ z, f z = f a := by
    intro a ha z
    by_contra ne
    have witness : Moves f univ a := ⟨z,by simp,ne⟩
    exact (by decide : ¬ 1 ≤ (0:ℕ)) (cap a ha 1
      (.step (Subset.refl _) witness (.empty _)))
  intro x y
  by_cases hx : f x = side
  · exact (eq x hx y).symm
  by_cases hy : f y = side
  · exact eq y hy x
  exact (show ∀ u v w : Bool, u ≠ w → v ≠ w → u = v by decide) _ _ _ hx hy

theorem drop (cap : Bounded (b+1) side f) (move : ∀ x, Moves f S x) (y : Input I) :
    Bounded b side (pin S y f) := by
  intro z hz k pack
  have big := Packing.step (subset_univ S) (move (fixBits S y z)) (unpin y pack)
  exact Nat.le_of_succ_le_succ (cap _ hz (k+1) big)

theorem learns {z : Tape I d} (right : Closed z f) (small : Low d f)
    (cap : Bounded b side f) (x : Input I) : (learn z f b).run x = f x := by
  induction b generalizing f with
  | zero => exact no_move cap _ _
  | succ b ih =>
    have ok := grow_spec f d small (recognize right)
    rw [learn]
    try dsimp only
    split
    next h =>
      rcases ok with ⟨_,flat⟩|⟨ne,_⟩
      · exact flat _ _
      · exact False.elim (ne.ne_empty h)
    next h =>
      rcases ok with ⟨e,_⟩|⟨_,move⟩
      · exact False.elim (h e)
      rw [segment_run,toList_toFinset]
      exact (ih (descend right _ _) (pin_low small _ _) (drop cap move _)).trans
        (restrict_run _ _ _)

/-- At least three quarters of all fair input tables make the actual
output correct everywhere. The depth guarantee holds for every table. -/
theorem exact_oracle (small : Low d f) (cap : Bounded b side f) :
    (∀ z : Tape I d, height (learn z f b) ≤ d*b ∧ (learn z f b).leaves ≤ 2^(d*b)) ∧
    3 * Fintype.card (Tape I d) ≤
      4 * (univ.filter fun z : Tape I d => ∀ x, (learn z f b).run x = f x).card := by
  refine ⟨fun z => ⟨depth _ _ _,(number _).trans
    (Nat.pow_le_pow_right (by decide) (depth _ _ _))⟩,?_⟩
  let right := fun z : Tape I d => Honest z (allChecks f d)
  have sub : (univ.filter right) ⊆
      (univ.filter fun z : Tape I d => ∀ x, (learn z f b).run x = f x) := by
    intro z hz
    have hit : Honest z (allChecks f d) := (mem_filter.mp hz).2
    have closed : Closed z f := by
      intro S y g hg
      exact hit _ (mem_biUnion.mpr ⟨(S,y),mem_univ _,hg⟩)
    exact mem_filter.mpr ⟨mem_univ _,learns closed small cap⟩
  have split := filter_card_add_filter_neg_card_eq_card (s := univ) right
  rw [card_univ] at split
  have bad : 4 * (univ.filter fun z => ¬ right z).card ≤ Fintype.card (Tape I d) :=
    reliable small
  exact (show 3 * Fintype.card (Tape I d) ≤ 4 * (univ.filter right).card by omega).trans
    (Nat.mul_le_mul_left _ (card_le_card sub))

end Direct.Oracle
