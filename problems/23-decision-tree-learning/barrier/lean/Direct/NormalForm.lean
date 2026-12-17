import Direct.Touching

/-! One explicit list of conjunctions. Label true means DNF. Label
false means CNF with each clause described by its falsifying pattern.
Contradictory terms can be removed before supplying the list. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section

namespace Direct.Normal

structure Box (I : Type) where
  keys : Finset I
  value : Input I

structure Form (I : Type) where
  label : Bool
  terms : List (Box I)

variable {I : Type}

def Box.holds (t : Box I) (x : Input I) := Agrees t.keys x t.value
def Form.active (h : Form I) (x : Input I) := ∃ t ∈ h.terms, t.holds x
def Form.run (h : Form I) (x : Input I) := if h.active x then h.label else !h.label
def Form.wide (h : Form I) (K : ℕ) (x : Input I) :=
  ∃ t ∈ h.terms, K < t.keys.card ∧ t.holds x

theorem hit {h : Form I} {x : Input I} {t : Box I}
    (ht : t ∈ h.terms) (yes : t.holds x) : h.run x = h.label :=
  if_pos (show h.active x from ⟨t,ht,yes⟩)

theorem match_box {x y : Input I} {t : Box I} (atX : t.holds x)
    (same : Agrees t.keys y x) : t.holds y :=
  fun i hi => (same i hi).trans (atX i hi)

variable [DecidableEq I] [Fintype I] {K W : ℕ}

def mistakes (h : Form I) (target : Input I → Bool) :=
  univ.filter fun x => h.run x ≠ target x

theorem wide_mass (h : Form I) (small : 8*h.terms.length ≤ 2^K) :
    16 * (univ.filter (h.wide K)).card ≤ Fintype.card (Input I) := by
  let A := Fin h.terms.length
  let E := fun i : A => univ.filter fun x => K < (h.terms.get i).keys.card ∧ (h.terms.get i).holds x
  have per : ∀ i : A, (E i).card * 2^(K+1) ≤ Fintype.card (Input I) := by
    intro i
    by_cases big : K < (h.terms.get i).keys.card
    · refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) big)) ?_
      apply pinned_bound _ _ (h.terms.get i).value
      exact fun x hx => (mem_filter.mp hx).2.2
    have empty : E i = ∅ := by
      ext x
      exact iff_of_false (fun hx => big (mem_filter.mp hx).2.1) (not_mem_empty _)
    rw [empty,card_empty,zero_mul]
    exact Nat.zero_le _
  have sub : univ.filter (h.wide K) ⊆ univ.biUnion E := by
    intro x hx
    obtain ⟨t,ht,large,on⟩ := (mem_filter.mp hx).2
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ht
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [hi]
    exact ⟨large,on⟩
  have total := sum_le_sum (s := univ) (fun i _ => per i)
  rw [← Finset.sum_mul,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at total
  have e := (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans total
  rw [pow_succ] at e
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^K by positivity)
  linarith only [e,Nat.mul_le_mul_right (Fintype.card (Input I)) small]

/-- Choose the slice with selector equal to the output polarity.
The selected term must certify raw zero over the entire slice.
The theorem allows unlimited overlap between output terms. -/
theorem pure_box (h : Form I) (f : Input I → Bool) (z : I)
    (many : Fintype.card (Input I) ≤
      4 * (univ.filter fun x => x z = h.label ∧ f x = false).card)
    (width : ∀ y, f y = true → (sensitive f y).card ≤ W)
    (small : 8*h.terms.length ≤ 2^K)
    (acc : 8*2^W*(mistakes h (fun x => f x != x z)).card ≤ Fintype.card (Input I)) :
    ∃ t ∈ h.terms, t.keys.card ≤ K ∧
      (∀ x, t.holds x → x z = h.label → f x = false) ∧
      ∃ x, t.holds x ∧ x z = h.label := by
  let E := mistakes h (fun x => f x != x z)
  let A := univ.filter fun x => x z = h.label ∧ f x = false
  let L := univ.filter (h.wide K)
  have pay : ∃ x ∈ A \ L, x ∉ E ∧ ¬touches f E x := by
    by_contra! none
    have bound : (A \ L).card ≤ E.card * 2^W := by
      apply charge _ width
      intro x hx
      by_cases e : x ∈ E
      · exact .inl e
      exact .inr (none x hx e)
    have sub : A ⊆ (A \ L) ∪ L := by
      intro x hx
      by_cases hx' : x ∈ L
      · exact mem_union_right _ hx'
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hx'⟩)
    have sizes := (card_le_card sub).trans (card_union_le _ _)
    have low : Fintype.card (Input I) ≤ 4 * A.card := many
    have cost : 8*2^W*E.card ≤ Fintype.card (Input I) := acc
    have deep : 16*L.card ≤ Fintype.card (Input I) := wide_mass h small
    have pos : 0 < Fintype.card (Input I) := Fintype.card_pos
    linarith only [low,cost,deep,sizes,pos,bound]
  obtain ⟨x,hx,correct,clear⟩ := pay
  obtain ⟨atA,short⟩ := mem_sdiff.mp hx
  obtain ⟨_,bit,zero⟩ := mem_filter.mp atA
  have right : h.run x = h.label := by
    by_contra ne
    apply correct
    exact mem_filter.mpr ⟨mem_univ _,by simpa [bit,zero] using ne⟩
  have chosen : h.active x := by
    by_contra not
    have e := right
    unfold Form.run at e
    rw [if_neg not] at e
    exact (by decide : ∀ a : Bool, (!a) ≠ a) _ e
  obtain ⟨t,ht,on⟩ := chosen
  have cap : t.keys.card ≤ K :=
    le_of_not_gt (fun l => short (mem_filter.mpr ⟨mem_univ _,t,ht,l,on⟩))
  refine ⟨t,ht,cap,?_,x,on,bit⟩
  intro y hy sz
  by_contra ne
  have one : f y = true := Bool.eq_true_of_not_eq_false ne
  apply clear
  refine ⟨insert z t.keys,⟨y,?_,one⟩,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact sz.trans bit.symm
    exact (hy i hi).trans (on i hi).symm
  intro p same high
  have holds : t.holds p := match_box on (fun i hi => same i (mem_insert_of_mem hi))
  have key := (same _ (mem_insert_self _ _)).trans bit
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change h.run p ≠ (f p != p z)
  rw [hit ht holds,high,key]
  cases h.label <;> decide

end Direct.Normal
