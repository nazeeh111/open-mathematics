import Direct.PrimeCharge

/-! Cover a certificate with one zero pin after a proposed
compensating one pin has been identified. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Prices

set_option maxHeartbeats 1600000

variable {I : Type} [DecidableEq I] {f : Fn I} {B S V U P : Finset I}
    {o x : Input I} {i j : I} (b : Prices f B o)

theorem pair_covered (mono : Mono f P x)
    (ip : i ∈ P) (ib : i ∈ B) (zero : x i = o i)
    (ones : ∀ v ∈ P, v ∈ B → v ≠ i → x v ≠ o v)
    (jp : j ∈ P) (jb : j ∈ B) (ne : j ≠ i)
    (edge : rank f B o j ≤ rank f B o i+1) :
    1 ≤ b.payment P x := by
  have bit := ones j jp jb ne
  have low := b.one_zeros P x ip zero
  have high := b.active P x jp bit
  have bank := b.two_bits P x ib jb ne.symm
  by_cases need : b.w j < b.w i
  case neg => linarith only [low,high,bank,b.supplement_pos P x i j,need]
  by_cases active : adds (B := B) (f := f) (o := o) P x i j
  · have eq : b.supplement P x i j = b.w i - b.w j := if_pos ⟨need,edge,active⟩
    linarith only [low,high,bank,eq]
  have clear : ¬(loss f B o i j = B.card ∨ forces B P x (second f B o i j) false) :=
    fun h => active ⟨ip,zero,jp,bit,h⟩
  have lt := lt_of_le_of_ne (loss_le f B o i j) (fun h => clear (Or.inl h))
  let U := (pair f B o i j).set
  let T := ((P ∩ B).erase i).erase j
  obtain ⟨sub,ui,uj,size,_,_⟩ := second_spec b.top ib jb lt
  have outside : ∀ a ∈ T, (a ∈ P ∧ a ∈ B) ∧ a ≠ i ∧ a ≠ j := by
    intro a ha
    obtain ⟨nj,m⟩ := mem_erase.mp ha
    obtain ⟨ni,h⟩ := mem_erase.mp m
    exact ⟨mem_inter.mp h,ni,nj⟩
  have inside : T ⊆ B := fun a ha => (outside a ha).1.2
  have compat : ∀ a ∈ P, a ∈ B → a ∈ T ∨ (a ∈ U ∧ turn j o a = x a) := by
    intro a ap ab
    by_cases h : a = i
    · subst a
      exact Or.inr ⟨ui,by simp [turn,ne.symm,zero]⟩
    by_cases eq : a = j
    · subst a
      have z : (!(o j)) = x j :=
        (show ∀ v w : Bool, v ≠ w → (!w) = v by decide) _ _ bit
      exact Or.inr ⟨uj,by simpa only [turn,if_pos rfl] using z⟩
    exact Or.inl (mem_erase.mpr ⟨eq,mem_erase.mpr ⟨h,mem_inter.mpr ⟨ap,ab⟩⟩⟩)
  have all : ∀ a ∈ T, x a ≠ o a := by
    intro a ha
    obtain ⟨⟨ap,ab⟩,ni,_⟩ := outside a ha
    exact ones a ap ab ni
  have changed : ∀ a ∈ T, x a ≠ turn j o a := fun a ha => by
    simpa only [turn,if_neg (outside a ha).2.2] using all a ha
  have openC : ¬forces B P x (coeff f B (turn j o) U) false :=
    fun h => clear (Or.inr h)
  obtain ⟨V,small,nz,witness⟩ := add_group mono (size.trans_lt lt)
    inside compat changed openC
  have cap : ∀ a ∈ V, rank f B o a ≤ loss f B o i j + V.card := by
    intro a ha
    have ub : rank f B o a ≤ (U ∪ V).card := by
      rcases witness with full|hit
      · exact (rank_le _ _ _ _).trans (card_le_card full)
      exact switched_upper (union_subset sub (small.trans inside)) (mem_union_right _ ha)
        (mem_union_left _ uj) (outside a (small ha)).2.2 hit
    refine ub.trans ((card_union_le U V).trans ?_)
    exact Nat.add_le_add_right size.le _
  have set : V ⊆ P := fun a ha => (outside a (small ha)).1.1
  have got := b.active_sum P x set (fun a ha => all a (small ha)) cap
  have top := (b.fair.edge i j edge).trans ((Price.pay_one (card_pos.mpr nz)).trans got)
  have noI : i ∉ V := fun h => (outside _ (small h)).2.1 rfl
  have noJ : j ∉ V := fun h => (outside _ (small h)).2.2 rfl
  have e := b.portion_le P x (insert_subset ib (insert_subset jb (small.trans inside)))
  rw [sum_insert (show i ∉ insert j V by simp [ne.symm,noI]),sum_insert noJ] at e
  linarith only [low,high,top,e]

end Direct.Primes.Prices
