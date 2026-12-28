import Direct.ProbePlayback
import Direct.ProbePlant

/-! For any fixed input distribution given by a finite sample space,
some fixed list of planted cliques gives a small approximating tree.
The theorem allows the support to depend arbitrarily on the input. -/

open Finset UniformBarrier Direct.Probe Direct.Probe.Plant
open scoped Classical
noncomputable section
namespace Direct.Erasure

variable {h r d s q : ℕ} {I Z : Type} [Fintype Z]

def Fixed (f : Graph h → Input I → Bool) (S : Input I → Finset (Edge h)) :=
  ∀ x (G H : Graph h), (∀ e ∈ S x, G e = H e) → f G x = f H x

def bad (A : Finset (Edge h)) := A.biUnion meet

theorem few (A : Finset (Edge h)) (small : A.card ≤ q) :
    h*h*(bad A).card ≤ q*Fintype.card (Assignment h) := by
  unfold bad
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  have bound := sum_le_sum (s := A) (fun e _ => fraction e)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at bound
  exact bound.trans (Nat.mul_le_mul_right _ small)

theorem inert {f : Graph h → Input I → Bool} {S : Input I → Finset (Edge h)}
    (loc : Fixed f S) (G : Graph h) (x : Input I) (w : Assignment h) (skip : w ∉ bad (S x)) :
    f (Plant.add G w) x = f G x := by
  apply loc
  intro e he
  have outside : ¬(e.1.1 < e.2.1 ∧ w e.1.1 = e.1.2 ∧ w e.2.1 = e.2.2) := by
    intro present
    exact skip (mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_univ _,present⟩⟩)
  exact if_neg outside

theorem exchange (G : Graph h) (v w : Assignment h) :
    Plant.add (Plant.add G v) w = Plant.add (Plant.add G w) v := by
  funext e
  unfold Plant.add
  split <;> split <;> rfl

theorem exact_if_hit {f : Graph h → Input I → Bool}
    {S : Input I → Finset (Edge h)} (loc : Fixed f S) (yes : YesCost f d s)
    (G : Graph h) (v : Fin r → Assignment h) (pos : 0 < r) :
    ∃ t : UniformBarrier.Tree I, height t ≤ (2*r-1)*d ∧ t.leaves ≤ s^(2*r-1) ∧
      ∀ x, (∃ i, v i ∉ bad (S x)) → t.run x = f G x := by
  let A := fun i => Plant.add G (v i)
  let B := fun i j => Plant.add (A i) (v j)
  letI : NeZero r := ⟨pos.ne'⟩
  obtain ⟨p,cost,run⟩ := plan A B univ univ_nonempty
  rw [card_univ,Fintype.card_fin] at cost
  let label := fun (H : Graph h) => if ∃ w, Clique H w then f H else f (A 0)
  have ordered : ∀ H w, Clique H w → label H = f H := by
    intro H w found
    exact if_pos ⟨w,found⟩
  have cover : ∀ H, Bounded (label H) d s := by
    intro H
    unfold label
    split
    · rename_i hp; exact yes _ hp
    exact yes _ ⟨_,Plant.clique G (v 0)⟩
  obtain ⟨t,depth,size,spec⟩ := substitute p label cover
  have ps : 0 < s := by
    obtain ⟨u,h₁,h₂,h₃⟩ := cover G
    apply lt_of_lt_of_le _ h₂
    clear h₁ h₂ h₃
    induction u <;> simp only [Tree.leaves] <;> omega
  have cap : p.cost ≤ 2*r-1 := by omega
  refine ⟨t,depth.trans (Nat.mul_le_mul_right _ cap),size.trans (Nat.pow_le_pow_right ps cap),?_⟩
  rintro x ⟨i,skip⟩
  have ax : ∀ j, label (A j) = f (A j) := fun j => ordered _ _ (Plant.clique G (v j))
  have bx : ∀ j k, label (B j k) = f (B j k) := fun j k => ordered _ _ (Plant.clique (A j) (v k))
  rw [spec]
  refine (run (fun H => label H x) i (mem_univ _) ?_).trans ?_
  swap
  · rw [ax]; exact inert loc G x _ skip
  intro j _
  simp only [bx,Function.comp_apply,ax,B,A]
  rw [exchange G (v i) (v j)]
  exact ⟨inert loc _ x _ skip,inert loc _ x _ skip⟩

theorem approximate {f : Graph h → Input I → Bool}
    {S : Input I → Finset (Edge h)} (loc : Fixed f S) (budget : ∀ x, (S x).card ≤ q)
    (yes : YesCost f d s) (G : Graph h) (draw : Z → Input I) (pos : 0 < r) :
    ∃ t : UniformBarrier.Tree I, height t ≤ (2*r-1)*d ∧ t.leaves ≤ s^(2*r-1) ∧
      (h*h)^r*(univ.filter fun z => t.run (draw z) ≠ f G (draw z)).card ≤
        q^r*Fintype.card Z := by
  letI : Nonempty (Assignment h) := ⟨id⟩
  obtain ⟨v,acc⟩ := choose_draw (r := r) (k := r)
    (fun z => bad (S (draw z))) (fun z => few _ (budget (draw z)))
  rw [Nat.choose_self,one_mul] at acc
  obtain ⟨t,depth,size,ok⟩ := exact_if_hit loc yes G v pos
  refine ⟨t,depth,size,?_⟩
  apply le_trans _ acc
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _,Plant.full _ _ ?_⟩
  intro i
  by_contra away
  exact (mem_filter.mp hz).2 (ok _ ⟨i,away⟩)

theorem exact_of_cover {f : Graph h → Input I → Bool}
    {S : Input I → Finset (Edge h)} (loc : Fixed f S) (budget : ∀ x, (S x).card ≤ q)
    (yes : YesCost f d s) (G : Graph h) (v : Fin r → Assignment h)
    (all : ∀ A : Finset (Edge h), A.card ≤ q → ∃ i, v i ∉ bad A) :
    Bounded (f G) ((2*r-1)*d) (s^(2*r-1)) := by
  obtain ⟨i,_⟩ := all ∅ (by simp)
  obtain ⟨t,depth,size,ok⟩ := exact_if_hit loc yes G v (Nat.zero_le i.val |>.trans_lt i.isLt)
  exact ⟨t,depth,size,funext fun x => ok x (all _ (budget x))⟩

end Direct.Erasure
