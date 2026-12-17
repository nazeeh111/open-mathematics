import Direct.PrimeMass

/-! Opposite-label certificates outside a fixed set give a one-sided
weighted count. At each branch a variable determines just one possible bit. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Depth

set_option maxHeartbeats 1800000

variable {I J : Type} [DecidableEq I] {B S T E : Finset I} {f : Fn I}
    {n k : ℕ} {q : ℝ} {A : Finset J} {P : J → Finset I} {x : J → Input I}
    {y z : Input I} {i : I} {b : Bool}

/-- Each input of the opposite sign has a certificate using any number
of coordinates from B, and at most k other coordinates. -/
def Short (f : Fn I) (B : Finset I) (k : ℕ) (b : Bool) :=
  ∀ y, f y ≠ b → ∃ T : Finset I, T.card ≤ k ∧ Mono f (B ∪ T) y

def Remaining (A : Finset J) (P : J → Finset I) (B S E : Finset I) :=
  ∀ j ∈ A, ∀ i ∈ P j, i ∈ B → i ∈ S ∨ i ∈ E

omit [DecidableEq I] in
theorem done (pos : 0 < q) (v : Valid A P x f) (inc : Includes A P x S z)
    (mono : Mono f S z) : total q A P ≤ weightP q S := by
  have same : ∀ j ∈ A, P j = S := by
    intro j hj
    exact Subset.antisymm ((v.2 _ hj).2 _ (inc _ hj).1
      (mono.transfer (inc _ hj).2)) (inc _ hj).1
  have one : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj l hl
    apply v.1 _ hj _ hl ((same _ hj).trans (same _ hl).symm)
    rw [same _ hj]
    exact fun i hi => ((inc _ hj).2 _ hi).trans ((inc _ hl).2 _ hi).symm
  have eq : ∀ j ∈ A, weightP q (P j) = weightP q S := by
    intro j hj
    rw [same _ hj]
  rw [total,sum_congr rfl eq,sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (weightP_nonneg pos _) (by exact_mod_cast one)

theorem oppose (p : Prime f S z) (mono : Mono f T y) (diff : f y ≠ f z) :
    ∃ i ∈ S, i ∈ T ∧ z i ≠ y i := by
  by_contra! no
  let t := fixBits S z y
  apply diff
  have eq : Agrees T t y := by
    intro i hi
    by_cases mem : i ∈ S
    · exact (if_pos mem).trans (no i mem hi)
    exact if_neg mem
  exact (mono _ eq).symm.trans (p.1 t (fun _ mem => if_pos mem))

theorem branch (v : Valid A P x f) (inc : Includes A P x S z)
    (rem : Remaining A P B S ∅) (label : ∀ j ∈ A, f (x j) = b)
    (agree : Agrees S y z) (diff : f y ≠ b) (mono : Mono f (B ∪ T) y)
    (j : J) (hj : j ∈ A) :
    ∃ i ∈ T \ S, i ∈ P j ∧ x j i ≠ y i := by
  obtain ⟨i,hp,mem,ne⟩ := oppose (v.2 j hj) mono (by rw [label _ hj];exact diff)
  have out : i ∉ S := fun h => ne (((inc _ hj).2 i h).trans (agree _ h).symm)
  have outside : i ∉ B := by
    intro ib
    have impossible := (rem _ hj _ hp ib).resolve_left out
    simp at impossible
  exact ⟨i,mem_sdiff.mpr ⟨(mem_union.mp mem).resolve_left outside,out⟩,hp,ne⟩

theorem extend_pins (inc : Includes A P x S z) (b : Bool)
    (test : J → Prop) (matchBit : ∀ j ∈ A, test j → i ∈ P j ∧ x j i = b) :
    Includes (portion A test) P x (insert i S) (Function.update z i b) := by
  intro j hj
  obtain ⟨mem,h⟩ := in_portion.mp hj
  obtain ⟨ip,e⟩ := matchBit j mem h
  refine ⟨insert_subset ip (inc j mem).1,?_⟩
  intro k hk
  by_cases eq : k = i
  · subst k; simp [e]
  simpa only [Function.update_of_ne eq] using (inc _ mem).2 k ((mem_insert.mp hk).resolve_left eq)

variable [Fintype I]

theorem residual (pos : 0 < q) (cap : (k:ℝ) ≤ q) (short : Short f B k b)
    (v : Valid A P x f) (inc : Includes A P x S z)
    (rem : Remaining A P B S ∅) (label : ∀ j ∈ A, f (x j) = b)
    (fuel : Fintype.card I ≤ n + S.card) :
    total q A P ≤ weightP q S := by
  induction n using Nat.strong_induction_on generalizing A S z with
  | h n ih =>
    by_cases forced : ∀ y, Agrees S y z → f y = b
    · exact done pos v inc (fun y agree =>
        (forced _ agree).trans (forced z (fun _ _ => rfl)).symm)
    push_neg at forced
    obtain ⟨y,agree,diff⟩ := forced
    obtain ⟨T,small,mono⟩ := short y diff
    let test := fun (i : I) (j : J) => i ∈ P j ∧ x j i ≠ y i
    apply le_trans (union_total (P := P) pos (T \ S) test
      (branch v inc rem label agree diff mono))
    calc
      _ ≤ ∑ _ ∈ T \ S, weightP q S * (1/q) := by
        apply sum_le_sum
        intro i hi
        have out := (mem_sdiff.mp hi).2
        have card := card_insert_of_not_mem out
        have enough := card_le_univ (insert i S)
        have next := extend_pins (i := i) inc (!y i) (test i) (fun j _ h =>
          ⟨h.1,(show ∀ x v : Bool, x ≠ v → x = (!v) by decide) _ _ h.2⟩)
        have e := ih (n-1) (by omega) (v.sub (portion_sub A (test i))) next
          (fun j hj l hl t => (rem j (in_portion.mp hj).1 l hl t).imp_left
            (fun h => mem_insert_of_mem h))
          (fun j hj => label j (in_portion.mp hj).1) (by omega)
        simpa only [weightP,card,pow_succ] using e
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have h : ((T \ S).card:ℝ) ≤ q :=
          le_trans (by exact_mod_cast (show (T \ S).card ≤ k from (card_le_card sdiff_subset).trans small)) cap
        rw [mul_left_comm,← mul_div_assoc,mul_one]
        exact mul_le_of_le_one_right (weightP_nonneg pos S) ((div_le_one pos).mpr h)

end Direct.Primes.Depth
