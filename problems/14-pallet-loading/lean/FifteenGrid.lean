import SampleLayers

/-! Arbitrarily placed rectangular grids. Separation is checked
between bounding boxes, so the construction can include packings
that do not have a guillotine dissection. -/

namespace PalletLoading.Support.Sampling.Profile.Fifteen
open Finset AxisChange Progression

structure Block where
  x : ℕ
  y : ℕ
  turned : Bool
  cols : ℕ
  rows : ℕ

def Block.right (B : Block) (a b : ℕ) := B.x+B.cols*size a b B.turned
def Block.top (B : Block) (a b : ℕ) := B.y+B.rows*size b a B.turned
def Block.count (B : Block) (t : Bool) := if B.turned=t then B.cols*B.rows else 0
def Apart (a b : ℕ) (B C : Block) :=
  B.right a b≤C.x ∨ C.right a b≤B.x ∨ B.top a b≤C.y ∨ C.top a b≤B.y

structure Layout (W H a b k l : ℕ) {n : ℕ} (B : Fin n → Block) : Prop where
  h : (∑ i, (B i).count false)=k
  v : (∑ i, (B i).count true)=l
  inside : ∀ i, (B i).right a b≤W ∧ (B i).top a b≤H
  apart : ∀ i j, i≠j → Apart a b (B i) (B j)

variable {W H a b k l n : ℕ} {B : Fin n → Block}

private theorem span {i j : ℕ} (x w : ℕ) (lt : i<j) : x+i*w+w≤x+j*w := by
  rw [add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _

theorem Layout.sound (p : Layout W H a b k l B) : RealSplit W H a b k l := by
  classical
  let T := Σ i : Fin n, Fin (B i).cols × Fin (B i).rows
  let o (z : T) := (B z.1).turned
  let x (z : T) := (B z.1).x+z.2.1.val*size a b (o z)
  let y (z : T) := (B z.1).y+z.2.2.val*size b a (o z)
  have count (t : Bool) :
      (∑ z : T, if o z=t then (1:ℕ) else 0)=∑ i, (B i).count t := by
    unfold T
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    by_cases e : (B i).turned=t <;> simp [o,Block.count,e]
  have hor := (count false).trans p.h
  have ver := (count true).trans p.v
  have card : Fintype.card T=k+l := by
    rw [← hor,← ver,← sum_add_distrib]
    have one (i : T) : (if o i=false then (1:ℕ) else 0) +
        (if o i=true then (1:ℕ) else 0)=1 := by cases o i <;> simp
    rw [sum_congr rfl (fun i _ => one i)]
    simp
  have bounds (z : T) :
      x z+size a b (o z)≤(B z.1).right a b ∧
      y z+size b a (o z)≤(B z.1).top a b :=
    ⟨span _ _ z.2.1.isLt,span _ _ z.2.2.isLt⟩
  have inside (z : T) : x z+size a b (o z)≤W ∧ y z+size b a (o z)≤H :=
    ⟨(bounds z).1.trans (p.inside _).1,(bounds z).2.trans (p.inside _).2⟩
  have clear (z u : T) (ne : z≠u) :
      x z+size a b (o z)≤x u ∨ x u+size a b (o u)≤x z ∨
      y z+size b a (o z)≤y u ∨ y u+size b a (o u)≤y z := by
    by_cases same : z.1=u.1
    · obtain ⟨i,r,s⟩ := z
      obtain ⟨j,t,w⟩ := u
      dsimp only at same
      subst j
      rcases lt_trichotomy r.val t.val with lt|eq|gt
      · exact Or.inl (span _ _ lt)
      · rcases lt_trichotomy s.val w.val with l|e|g
        · exact Or.inr (Or.inr (Or.inl (span _ _ l)))
        · exact False.elim (ne (by rw [Fin.ext eq,Fin.ext e]))
        · exact Or.inr (Or.inr (Or.inr (span _ _ g)))
      · exact Or.inr (Or.inl (span _ _ gt))
    have xlo (z : T) : (B z.1).x≤x z := Nat.le_add_right _ _
    have ylo (z : T) : (B z.1).y≤y z := Nat.le_add_right _ _
    rcases p.apart _ _ same with h|h|h|h
    · exact Or.inl ((bounds z).1.trans (h.trans (xlo u)))
    · exact Or.inr (Or.inl ((bounds u).1.trans (h.trans (xlo z))))
    · exact Or.inr (Or.inr (Or.inl ((bounds z).2.trans (h.trans (ylo u)))))
    · exact Or.inr (Or.inr (Or.inr ((bounds u).2.trans (h.trans (ylo z)))))
  let e := (Fintype.equivFinOfCardEq card).symm
  apply real_split_iff.mpr
  refine ⟨o ∘ e,?_,?_,x ∘ e,y ∘ e,fun i => inside (e i),
    fun i j ne => clear (e i) (e j) (fun h => ne (e.injective h))⟩
  · exact (e.sum_comp (fun i => if o i=false then (1:ℕ) else 0)).trans hor
  · exact (e.sum_comp (fun i => if o i=true then (1:ℕ) else 0)).trans ver

#print axioms Layout.sound
end PalletLoading.Support.Sampling.Profile.Fifteen
