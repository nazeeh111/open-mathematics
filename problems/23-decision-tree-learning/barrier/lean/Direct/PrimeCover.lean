import Direct.PrimePair

/-! Coverage in the two remaining cases. With no zero pins,
every extension of the exterior leaves the same possible
singleton. With one zero, a deficit leads to a compensating
group or to the ordered pair argument. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Prices

set_option maxHeartbeats 1600000
variable {I : Type} [DecidableEq I] {f : Fn I} {B P T V : Finset I}
    {o x : Input I} {i j : I} (b : Prices f B o)

theorem one_zero (mono : Mono f P x)
    (ip : i ∈ P) (ib : i ∈ B) (zero : x i = o i)
    (ones : ∀ v ∈ P, v ∈ B → v ≠ i → x v ≠ o v) : 1 ≤ b.payment P x := by
  by_cases hit : rank f B o i = B.card ∨ b.extra P x i false
  · have paid := b.literal_le P x ib
    rw [literal,if_pos ip,if_pos zero,if_pos hit] at paid
    linarith only [paid]
  have small := lt_of_le_of_ne (rank_le f B o i) (fun e => hit (Or.inl e))
  have info := b.first i small
  let T := (P ∩ B).erase i
  have sides : ∀ j ∈ T, j ≠ i ∧ j ∈ P ∧ j ∈ B := fun j hj =>
    ⟨(mem_erase.mp hj).1,mem_inter.mp (mem_of_mem_erase hj)⟩
  have sub : T ⊆ B := fun j h => (sides j h).2.2
  have pins : T ⊆ P := fun j h => (sides j h).2.1
  have matchB : ∀ j ∈ P, j ∈ B → j ∈ T ∨ j ∈ b.miss i ∧ o j = x j := by
    intro j jp jb
    by_cases e : j = i
    · subst j
      exact Or.inr ⟨info.mem,zero.symm⟩
    exact Or.inl (mem_erase.mpr ⟨e,mem_inter.mpr ⟨jp,jb⟩⟩)
  have changed : ∀ j ∈ T, x j ≠ o j := fun j h =>
    ones _ (pins h) (sub h) (sides j h).1
  obtain ⟨V,le,ne,c⟩ := add_group mono (info.size.trans_lt small) sub matchB changed
    (fun e => hit (Or.inr e))
  have cap : ∀ j ∈ V, rank f B o j ≤ rank f B o i + V.card := by
    intro j hj
    have e : rank f B o j ≤ (b.miss i ∪ V).card := by
      rcases c with full|good
      · exact (rank_le f B o j).trans (card_le_card full)
      exact single_upper (union_subset info.sub (le.trans sub)) (mem_union_right _ hj) good
    exact e.trans ((card_union_le _ _).trans (Nat.add_le_add_right info.size.le _))
  by_cases many : 2 ≤ V.card
  · have q := b.active_sum P x (le.trans pins) (fun j h => changed j (le h)) cap
    have m := (b.fair.upper i).trans ((Price.pay_two many).trans q)
    have no : i ∉ V := fun h => (sides _ (le h)).1 rfl
    have e := b.add_one P x ib (le.trans sub) no
    linarith only [m,e,b.one_zeros P x ip zero]
  have size : V.card = 1 := by have := card_pos.mpr ne; omega
  obtain ⟨j,hj⟩ := ne
  have edge := cap _ hj
  rw [size] at edge
  exact b.pair_covered mono ip ib zero ones (pins (le hj)) (sub (le hj))
    (sides _ (le hj)).1 edge

theorem singleton_only (mono : Mono f P x)
    (ones : ∀ v ∈ P, v ∈ B → x v ≠ o v)
    (lack : b.payment P x < 1) {y : Input I} (e : Agrees (P \ B) y x) :
    ∃ i ∈ P, i ∈ B ∧ rank f B o i = 1 ∧ coeff f B o {i} y = true := by
  let T := P ∩ B
  have sub : T ⊆ B := inter_subset_right
  have left : T ⊆ P := inter_subset_left
  have act : ∀ i ∈ T, x i ≠ o i := fun i h => ones i (left h) (sub h)
  have big := b.big
  have free : (B \ (∅ ∪ T)).Nonempty := by
    rw [empty_union]
    apply sdiff_nonempty.mpr
    intro all
    have inP : B ⊆ P := all.trans left
    have paid := b.active_sum P x inP (fun i h => act _ (all h))
      (fun i _ => rank_le f B o i)
    exact (not_le.mpr lack) ((Price.full (by omega : 2 ≤ B.card)).trans
      (paid.trans (b.portion_le P x (Subset.refl _))))
  have matchB : ∀ i ∈ P, i ∈ B → i ∈ T ∨ (i ∈ (∅ : Finset I) ∧ o i = x i) :=
    fun _ ip ib => Or.inl (mem_inter.mpr ⟨ip,ib⟩)
  have live : coeff f B o ∅ y = true := by
    simp only [coeff,pin,sdiff_empty]
    exact b.top.all _
  obtain ⟨V,le,nz,h⟩ := force_group mono sub (show Disjoint (∅ : Finset I) T by simp) matchB act free e live
  rw [empty_union] at h
  have cap : ∀ i ∈ V, rank f B o i ≤ V.card :=
    fun i hi => single_upper (le.trans sub) hi ⟨y,h⟩
  have narrow : V.card = 1 := by
    by_contra no
    have many : 2 ≤ V.card := by have := card_pos.mpr nz; omega
    have paid := b.active_sum P x (le.trans left) (fun i h => act _ (le h)) cap
    exact (not_le.mpr lack) ((Price.full many).trans (paid.trans (b.portion_le P x (le.trans sub))))
  obtain ⟨i,hi⟩ := card_eq_one.mp narrow
  have mem : i ∈ V := by simp [hi]
  have inB := sub (le mem)
  have eq : rank f B o i = 1 :=
    le_antisymm ((cap _ mem).trans_eq narrow) (rank_pos f B o inB)
  exact ⟨i,left (le mem),inB,eq,hi ▸ h⟩

theorem covered (mono : Mono f P x) : 1 ≤ b.payment P x := by
  by_cases hasZero : ∃ i ∈ P, i ∈ B ∧ x i = o i
  · obtain ⟨i,ip,ib,zero⟩ := hasZero
    by_cases more : ∃ j ∈ P, j ∈ B ∧ j ≠ i ∧ x j = o j
    · obtain ⟨j,jp,jb,ne,z⟩ := more
      have e := b.two_bits P x ib jb ne.symm
      linarith only [e,b.one_zeros P x ip zero,b.one_zeros P x jp z,
        b.supplement_pos P x i j,b.half i,b.half j]
    exact b.one_zero mono ip ib zero (fun j jp jb n v => more ⟨j,jp,jb,n,v⟩)
  have ones : ∀ i ∈ P, i ∈ B → x i ≠ o i :=
    fun i ip ib v => hasZero ⟨i,ip,ib,v⟩
  by_contra! lack
  obtain ⟨i,ip,ib,ri,_⟩ := b.singleton_only mono ones lack (y := x) (fun _ _ => rfl)
  have info := b.first_bit ri
  have yes : b.extra P x i true := by
    intro y e
    obtain ⟨j,jp,jb,rj,top⟩ := b.singleton_only mono ones lack e
    have eq : i = j := by
      by_contra ne
      have bank := b.two_bits P x ib jb ne
      have a := b.active P x ip (ones _ ip ib)
      have c := b.active P x jp (ones _ jp jb)
      linarith only [bank,lack,a,c,info.2,(b.first_bit rj).2,b.supplement_pos P x i j]
    rwa [info.1,eq]
  have paid := b.literal_le P x ib
  rw [literal,if_pos ip,if_neg (ones _ ip ib),if_pos (And.intro ri yes)] at paid
  linarith only [paid,lack,info.2]

end Direct.Primes.Prices
