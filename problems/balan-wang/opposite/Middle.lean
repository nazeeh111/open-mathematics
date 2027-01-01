import ProjectionBase
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Tauto

/-!
An exact-rank comparison for arbitrary real log weights on the
(k+1)-subsets of a (2k+1)-set. The application uses log volumes.
The proof does not assume Pluecker relations or a probability model.
-/
namespace CriticalFrames.Middle
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α] {k : ℕ}

/-- Count four disjoint pieces by the two sets they come from. -/
theorem four (s t A B C D : Finset α)
    (ha : A ⊆ s ∩ t) (hb : B ⊆ s \ t)
    (hc : C ⊆ t \ s) (hd : ∀ x ∈ D, x ∉ s ∧ x ∉ t) :
    let v := (A ∪ B) ∪ (C ∪ D)
    v.card = A.card+B.card+(C.card+D.card) ∧
    (v ∩ s).card = A.card+B.card ∧ (v ∩ t).card = A.card+C.card := by
  have hA (x) : x ∈ A → x ∈ s ∧ x ∈ t := fun h => mem_inter.mp (ha h)
  have hB (x) : x ∈ B → x ∈ s ∧ x ∉ t := fun h => mem_sdiff.mp (hb h)
  have hC (x) : x ∈ C → x ∈ t ∧ x ∉ s := fun h => mem_sdiff.mp (hc h)
  have ab : Disjoint A B := disjoint_left.mpr (fun {_} x y => (hB _ y).2 (hA _ x).2)
  have ac : Disjoint A C := disjoint_left.mpr (fun {_} x y => (hC _ y).2 (hA _ x).1)
  have cd : Disjoint C D := disjoint_left.mpr (fun {_} x y => (hd _ y).2 (hC _ x).1)
  have both : Disjoint (A ∪ B) (C ∪ D) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    have p := hA x
    have q := hB x
    have r := hC x
    have z := hd x
    simp only [mem_union] at hx hy
    tauto
  let v := (A ∪ B) ∪ (C ∪ D)
  have vs : v ∩ s = A ∪ B := by
    ext x
    have p := hA x
    have q := hB x
    have r := hC x
    have z := hd x
    simp only [v,mem_inter,mem_union]
    tauto
  have vt : v ∩ t = A ∪ C := by
    ext x
    have p := hA x
    have q := hB x
    have r := hC x
    have z := hd x
    simp only [v,mem_inter,mem_union]
    tauto
  refine ⟨?_,?_,?_⟩
  · rw [card_union_of_disjoint both,card_union_of_disjoint ab,card_union_of_disjoint cd]
  · rw [vs,card_union_of_disjoint ab]
  · rw [vt,card_union_of_disjoint ac]

/-- The middle-distance graph of k-sets of a (2k-1)-set has diameter
at most two. This includes the single context when k=1. -/
theorem common (u s t : Finset α) (hu : u.card+1 = 2*k)
    (hs : s ⊆ u) (ht : t ⊆ u) (cs : s.card = k) (ct : t.card = k) :
    ∃ v ⊆ u, v.card = k ∧ (s \ v).card = k/2 ∧ (v \ t).card = k/2 := by
  let d := k/2
  let b := min d (s \ t).card
  have cst := card_union_add_card_inter s t
  have c1 := card_sdiff_add_card_inter s t
  have c2 := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at c2
  have sub : s ∪ t ⊆ u := union_subset hs ht
  have le := card_le_card sub
  have co := card_sdiff sub
  have ca : k-d-b ≤ (s ∩ t).card := by unfold b d; omega
  have cb : b ≤ (s \ t).card := min_le_right _ _
  have cc : b ≤ (t \ s).card := by omega
  have cd : d-b ≤ (u \ (s ∪ t)).card := by unfold b d; omega
  obtain ⟨A,hA,eA⟩ := exists_subset_card_eq ca
  obtain ⟨B,hB,eB⟩ := exists_subset_card_eq cb
  obtain ⟨C,hC,eC⟩ := exists_subset_card_eq cc
  obtain ⟨D,hD,eD⟩ := exists_subset_card_eq cd
  have zz : ∀ x ∈ D, x ∉ s ∧ x ∉ t := by
    intro x h
    have z := (mem_sdiff.mp (hD h)).2
    simp only [mem_union,not_or] at z
    exact z
  obtain ⟨e,f,g⟩ := four s t A B C D hA hB hC zz
  let v := (A ∪ B) ∪ (C ∪ D)
  have hv : v ⊆ u := by
    apply union_subset
    · exact union_subset (fun _ h => hs (mem_inter.mp (hA h)).1)
        (fun _ h => hs (mem_sdiff.mp (hB h)).1)
    · exact union_subset (fun _ h => ht (mem_sdiff.mp (hC h)).1)
        (fun _ h => (mem_sdiff.mp (hD h)).1)
  have m := card_sdiff_add_card_inter s v
  rw [inter_comm s v] at m
  have n := card_sdiff_add_card_inter v t
  have bd : b ≤ d := min_le_left _ _
  refine ⟨v,hv,?_,?_,?_⟩ <;> unfold v d at * <;> omega

def edge (f : Finset α → ℝ) (i j : α) (S : Finset α) : ℝ :=
  f (insert j S) - f (insert i S)

def adjusted (f : Finset α → ℝ) (g : α → ℝ) (i j : α) (S : Finset α) : ℝ :=
  edge f i j S + g j - g i

def Context (k : ℕ) (i j : α) (s : Finset α) : Prop :=
  s.card = k ∧ i ∉ s ∧ j ∉ s

theorem via_anchor (a : α) (f : Finset α → ℝ) (g : α → ℝ)
    (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ j, j ≠ a → ∀ S, Context k a j S → |adjusted f g a j S| ≤ L)
    (i j : α) (hi : i ≠ j) (S : Finset α) (hs : Context k i j S) :
    |adjusted f g i j S| ≤ 2*L := by
  obtain ⟨cs,si,sj⟩ := hs
  by_cases ia : i = a
  · subst i
    exact le_trans (h j (Ne.symm hi) S ⟨cs,si,sj⟩) (by linarith)
  by_cases ja : j = a
  · subst j
    have p := abs_le.mp (h i ia S ⟨cs,sj,si⟩)
    unfold adjusted edge at *
    apply abs_le.mpr
    constructor <;> linarith
  by_cases sa : a ∈ S
  · have ci : i ∉ S.erase a := fun x => si (mem_erase.mp x).2
    have cj : j ∉ S.erase a := fun x => sj (mem_erase.mp x).2
    have pos := card_pos.mpr (show S.Nonempty from ⟨a,sa⟩)
    have c := card_erase_of_mem sa
    have A : Context k a i (insert j (S.erase a)) := by
      refine ⟨?_,by simp [Ne.symm ja],by simp [hi,ci]⟩
      rw [card_insert_of_not_mem cj]
      omega
    have B : Context k a j (insert i (S.erase a)) := by
      refine ⟨?_,by simp [Ne.symm ia],by simp [Ne.symm hi,cj]⟩
      rw [card_insert_of_not_mem ci]
      omega
    have p := abs_le.mp (h i ia _ A)
    have q := abs_le.mp (h j ja _ B)
    unfold adjusted edge at p q ⊢
    rw [insert_comm a j,insert_erase sa] at p
    rw [insert_comm a i,insert_erase sa,insert_comm j i] at q
    apply abs_le.mpr
    constructor <;> linarith
  · have p := abs_le.mp (h i ia S ⟨cs,sa,si⟩)
    have q := abs_le.mp (h j ja S ⟨cs,sa,sj⟩)
    unfold adjusted edge at p q ⊢
    apply abs_le.mpr
    constructor <;> linarith


/-- Logarithmic version of the prescribed-sensor theorem. Any uniform
upper bound L for the specified opposite changes gives explicit
existence of log gains making every adjusted edge at most 2L. -/
theorem fixed [Fintype α] (hk : 0 < k) (hcard : Fintype.card α = 2*k+1)
    (a : α) (f : Finset α → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (test : ∀ j, j ≠ a → ∀ S T, Context k a j S → Context k a j T →
      (S \ T).card = k/2 → edge f a j S - edge f a j T ≤ L) :
    ∃ g : α → ℝ, g a = 0 ∧
       ∀ i j, i ≠ j → ∀ S, Context k i j S → |adjusted f g i j S| ≤ 2*L := by
  have per (j : α) : ∃ b : ℝ, j ≠ a → ∀ S, Context k a j S →
      |edge f a j S + b| ≤ L := by
    by_cases ja : j = a
    · exact ⟨0,fun hj => (hj ja).elim⟩
    let u := ((univ : Finset α).erase a).erase j
    have cu : u.card+1 = 2*k := by
      have hj : j ∈ (univ : Finset α).erase a := by simp [ja]
      unfold u
      rw [card_erase_of_mem hj,card_erase_of_mem (mem_univ _),card_univ,hcard]
      omega
    have cv (S : Finset α) : S ∈ u.powersetCard k ↔ Context k a j S := by
      rw [mem_powersetCard]
      constructor
      · rintro ⟨sub,c⟩
        refine ⟨c,?_,?_⟩
        · intro sa
          have z := sub sa
          simp [u] at z
        · intro sj
          have z := sub sj
          simp [u] at z
      · rintro ⟨c,sa,sj⟩
        refine ⟨?_,c⟩
        intro x hx
        have xa : x ≠ a := fun e => sa (e ▸ hx)
        have xj : x ≠ j := fun e => sj (e ▸ hx)
        simp [u,xa,xj]
    have ne : (u.powersetCard k).Nonempty := powersetCard_nonempty.mpr (by omega)
    obtain ⟨s,hs,top⟩ := exists_max_image _ (edge f a j) ne
    refine ⟨L-edge f a j s,?_⟩
    intro _ t ht
    have ts := (cv t).mpr ht
    have p := top t ts
    obtain ⟨sub,c⟩ := mem_powersetCard.mp hs
    obtain ⟨sub',c'⟩ := mem_powersetCard.mp ts
    obtain ⟨v,vs,vc,sv,vt⟩ := common u s t cu sub sub' c c'
    have hv := (cv v).mp (mem_powersetCard.mpr ⟨vs,vc⟩)
    have lo := test j ja s v ((cv s).mp hs) hv sv
    have hi := test j ja v t hv ht vt
    apply abs_le.mpr
    constructor <;> linarith
  let b := fun j => Classical.choose (per j)
  let g := fun j => if j = a then (0:ℝ) else b j
  have zero : g a = 0 := by simp [g]
  refine ⟨g,zero,?_⟩
  have inc : ∀ j, j ≠ a → ∀ S, Context k a j S → |adjusted f g a j S| ≤ L := by
    intro j hj S hS
    have e : g j = b j := by simp [g,hj]
    rw [adjusted,zero,e,sub_zero]
    exact Classical.choose_spec (per j) hj S hS
  exact fun i j ij S hs => via_anchor a f g L hL inc i j ij S hs

/-- Converse after cancellation of the two gain differences.
Here the two contexts may be at any distance. -/
theorem converse (f : Finset α → ℝ) (g : α → ℝ) (L : ℝ)
    (bound : ∀ i j, i ≠ j → ∀ S, Context k i j S → |adjusted f g i j S| ≤ L)
    (i j : α) (ij : i ≠ j) (s t : Finset α)
    (hs : Context k i j s) (ht : Context k i j t) :
    edge f i j s - edge f i j t ≤ 2*L := by
  have hi := (abs_le.mp (bound i j ij s hs)).2
  have lo := (abs_le.mp (bound i j ij t ht)).1
  unfold adjusted at hi lo
  linarith

end
end CriticalFrames.Middle

#print axioms CriticalFrames.Middle.four
#print axioms CriticalFrames.Middle.common
#print axioms CriticalFrames.Middle.via_anchor
#print axioms CriticalFrames.Middle.fixed
#print axioms CriticalFrames.Middle.converse
