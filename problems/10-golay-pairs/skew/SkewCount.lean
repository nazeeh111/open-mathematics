import IntegralSupport

/-! The number of sites available to two squares and a skew product. -/
open GolayDivision Finset
open scoped Pointwise
namespace GolaySkew
noncomputable section
set_option maxHeartbeats 3000000
set_option Elab.async false

lemma double_sum (s : Finset ℤ) :
    2 * (s+s).card ≤ s.card*s.card + s.card := by
  let p := s ×ˢ s
  let l := p.filter (fun x : ℤ × ℤ => x.1 ≤ x.2)
  let r := p.filter (fun x : ℤ × ℤ => x.2 ≤ x.1)
  have hu : l ∪ r = p := by
    ext a
    simp only [l,r,mem_union,mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h =>
      (le_total a.1 a.2).imp (And.intro h) (And.intro h)⟩
  have hi : l ∩ r ⊆ s.image (fun i => (i,i)) := by
    rintro ⟨a,b⟩ h
    simp only [l,r,p,mem_inter,mem_filter,mem_product] at h
    exact mem_image.mpr ⟨a,h.1.1.1,Prod.ext rfl (le_antisymm h.1.2 h.2.2)⟩
  have estimate (q : Finset (ℤ × ℤ)) (h : ∀ i ∈ s, ∀ j ∈ s, (i,j) ∈ q ∨ (j,i) ∈ q) :
      (s+s).card ≤ q.card := by
    apply le_trans _ (card_image_le (s:=q) (f:=fun x => x.1+x.2))
    apply card_le_card
    intro k hk
    rcases mem_add.mp hk with ⟨i,hi,j,hj,rfl⟩
    rcases h i hi j hj with t|t
    · exact mem_image.mpr ⟨(i,j),t,rfl⟩
    · exact mem_image.mpr ⟨(j,i),t,add_comm j i⟩
  have pl := estimate l (by
    intro i hi j hj
    simp only [l,p,mem_filter,mem_product,hi,hj,true_and]
    exact le_total i j)
  have pr := estimate r (by
    intro i hi j hj
    simp only [r,p,mem_filter,mem_product,hi,hj,true_and]
    exact le_total j i)
  have hcard := card_union_add_card_inter l r
  rw [hu,show p.card=s.card*s.card from card_product s s] at hcard
  have := (card_le_card hi).trans card_image_le
  omega

lemma square_sum (a b : R) :
    2*(a*a+b*b).support.card ≤
    a.support.card*a.support.card+a.support.card+
    (b.support.card*b.support.card+b.support.card) := by
  have u := (card_le_card (show (a*a+b*b).support ⊆ (a*a).support ∪ (b*b).support from Finsupp.support_add)).trans
    (card_union_le _ _)
  have v:=card_le_card (AddMonoidAlgebra.support_mul a a)
  have t:=card_le_card (AddMonoidAlgebra.support_mul b b)
  have h:=double_sum a.support
  have k:=double_sum b.support
  omega

lemma skew_sum (a b : R) :
    (b*rev a-a*rev b).support.card ≤ 2*(a.support.card*b.support.card) := by
  have u := (card_le_card (show (b*rev a-a*rev b).support ⊆ (b*rev a).support ∪ (a*rev b).support from Finsupp.support_sub)).trans
    (card_union_le _ _)
  have card_rev (c : R) : (rev c).support.card=c.support.card := by
    have e : (rev c).support = -c.support := by ext i; simp
    simp [e]
  have v := (card_le_card (AddMonoidAlgebra.support_mul b (rev a))).trans
    card_add_le
  have t := (card_le_card (AddMonoidAlgebra.support_mul a (rev b))).trans
    card_add_le
  rw [card_rev,Nat.mul_comm] at v
  rw [card_rev] at t
  omega

theorem support_bound (a b : R) :
    4*((b*rev a-a*rev b).support.card + (a*a+b*b).support.card : ℤ) ≤
    3*(energy a + energy b)^2 + 2*(energy a + energy b) := by
  have p := card_energy a
  have q := card_energy b
  have u : 2*((a*a+b*b).support.card:ℤ) ≤
      (a.support.card:ℤ)*a.support.card+a.support.card+
      ((b.support.card:ℤ)*b.support.card+b.support.card) := by exact_mod_cast square_sum a b
  have v : ((b*rev a-a*rev b).support.card:ℤ) ≤
      2*((a.support.card:ℤ)*b.support.card) := by exact_mod_cast skew_sum a b
  have t : ((a.support.card:ℤ)+b.support.card)^2 ≤ (energy a+energy b)^2 := by
    nlinarith [sq_nonneg (energy a+energy b-((a.support.card:ℤ)+b.support.card))]
  nlinarith [sq_nonneg ((a.support.card:ℤ)-b.support.card)]

#print axioms support_bound
end
end GolaySkew
