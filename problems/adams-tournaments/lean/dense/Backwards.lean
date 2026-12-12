import DenseCuts
import Mathlib.Data.Fintype.Perm

/-!
A complete implication for the backedge criterion in backedge-order.md.
The intermediate order can change. The tournament in the conclusion is
always the original labelled tournament, and both sides count arc sets.
-/
open OMA.S_opg_adams_conjecture OMA.AdamBridge
namespace Adam.Dense
open Finset

variable {n : ℕ} {A : Fin n → Fin n → Prop}

private theorem fst_ne_last {l : List (Fin n)} {b : Fin n} (h : l.Nodup)
    (hb : l.getLast? = some b) {p : Fin n × Fin n} (hp : p ∈ l.zip l.tail) :
    p.1 ≠ b := by
  induction l with
  | nil => simp at hp
  | cons v l ih =>
    cases l with
    | nil => simp at hp
    | cons w s =>
      have hw : (w :: s).getLast? = some b := by simpa using hb
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · intro he
        change v = b at he
        have hmem : b ∈ w :: s := by
          obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.mp hw
          rw [ht]
          simp
        exact (List.nodup_cons.mp h).1 (he.symm ▸ hmem)
      · exact ih h.of_cons hw hp

/-- Exchanging the two ends injects indirect forward paths into return
paths. The return via w is outside the image. -/
theorem shortcut_descent (hirr : ∀ i, ¬ A i i)
    (ht : ∀ i j, i ≠ j → (A i j ↔ ¬ A j i))
    {a b w : Fin n} (hab : A a b) (hbw : A b w) (hwa : A w a)
    (hs : ∀ x, A a x → A x b → False) :
    (cycles (reverse A a b)).ncard < (cycles A).ncard := by
  classical
  have ab : a ≠ b := fun e => hirr b (e ▸ hab)
  have bw : b ≠ w := fun e => hirr w (e ▸ hbw)
  have wa : w ≠ a := fun e => hirr a (e ▸ hwa)
  let σ := Equiv.swap a b
  let f : List (Fin n) → List (Fin n) := List.map σ
  have inv (l : List (Fin n)) : f (f l) = l := by
    induction l with
    | nil => rfl
    | cons v t ih =>
      change σ (σ v) :: f (f t) = v :: t
      rw [ih, Equiv.swap_apply_self]
  have inj : Function.Injective f := Function.LeftInverse.injective inv
  have sub : f '' (pathSet A a b \ {[a, b]}) ⊂ pathSet A b a := by
    constructor
    · rintro _ ⟨l, ⟨⟨hnd, hc, ha, hb⟩, hn⟩, rfl⟩
      refine ⟨hnd.map σ.injective, ?_, ?_, ?_⟩
      · rw [List.isChain_map, isChain_iff_forall_zip_tail]
        intro p hp
        have h := (isChain_iff_forall_zip_tail A l).mp hc p hp
        have h₁ := fst_ne_last hnd hb hp
        have h₂ := snd_ne_of_mem_zip_tail hnd ha hp
        by_cases e : p.1 = a
        · have ne : p.2 ≠ b := by
            intro he
            have heq : p = (a,b) := Prod.ext e he
            rw [heq] at hp
            exact hn (eq_pair_of_mem_zip_tail hnd ha hb hp)
          rw [e, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h₂ ne]
          exact (ht _ _ ne.symm).mpr (hs _ (e ▸ h))
        · rw [Equiv.swap_apply_of_ne_of_ne e h₁]
          by_cases he : p.2 = b
          · rw [he, Equiv.swap_apply_right]
            exact (ht _ _ e).mpr (fun ha' => hs _ ha' (he ▸ h))
          · rwa [Equiv.swap_apply_of_ne_of_ne h₂ he]
      · simp [f, σ, ha]
      · simp [f, σ, hb]
    · intro h
      have witness : [b,w,a] ∈ pathSet A b a := by
        refine ⟨?_, ?_, rfl, rfl⟩
        · simp [ab.symm, bw, wa]
        · exact List.isChain_cons_cons.mpr ⟨hbw, List.isChain_pair.mpr hwa⟩
      obtain ⟨l, ⟨⟨_, hc, _, _⟩, _⟩, he⟩ := h witness
      have heq : l = [a,w,b] := by
        rw [← inv l, he]
        simp [f, σ, Equiv.swap_apply_of_ne_of_ne wa bw.symm]
      rw [heq] at hc
      exact hs w hc.rel hc.tail.rel
  have hlt := Set.ncard_lt_ncard sub (pathSet_finite A b a)
  rw [Set.ncard_image_of_injective _ inj,
      Set.ncard_sdiff_singleton_of_mem (pair_mem_pathSet A a b hab ab)] at hlt
  apply decrease_of_paths A hirr ht a b hab
  unfold pathCount
  omega

/-- The positions increase along the proposed order. -/
def freeOrder (A : Fin n → Fin n → Prop) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k, i < j → j < k → A (p k) (p j) → A (p j) (p i) → A (p k) (p i) → False

noncomputable def back (A : Fin n → Fin n → Prop) (p : Equiv.Perm (Fin n)) :
    Finset (Fin n × Fin n) := by
  classical
  exact univ.filter fun e => e.1 < e.2 ∧ A (p e.2) (p e.1)

@[simp] theorem mem_back {p : Equiv.Perm (Fin n)} {i j : Fin n} :
    (i,j) ∈ back A p ↔ i < j ∧ A (p j) (p i) := by
  classical
  simp [back]

private theorem back_nonempty (hirr : ∀ i, ¬ A i i)
    (ht : ∀ i j, i ≠ j → (A i j ↔ ¬ A j i))
    (hc : ¬ ∀ i j k, A i j → A j k → A i k) (p : Equiv.Perm (Fin n)) :
    (back A p).Nonempty := by
  classical
  by_contra h
  have fwd (i j) (a : A i j) : p.symm i < p.symm j := by
    by_contra! h'
    rcases h'.eq_or_lt with e | e
    · exact hirr i (p.symm.injective e ▸ a)
    · apply h
      exact ⟨(p.symm j, p.symm i), mem_back.mpr ⟨e, by simpa⟩⟩
  apply hc
  intro i j k hij hjk
  have lt := lt_trans (fwd i j hij) (fwd j k hjk)
  have ne : i ≠ k := fun e => lt.ne (congrArg p.symm e)
  exact (ht i k ne).mpr (fun hki => (fwd _ _ hki).not_ge lt.le)

private theorem swap_decreases (ht : ∀ i j, i ≠ j → (A i j ↔ ¬ A j i))
    {p : Equiv.Perm (Fin n)} {i j : Fin n} (ij : i < j) (h : A (p j) (p i))
    (hs : ∀ x, A (p j) x → A x (p i) → False)
    (hr : ∀ x, A (p i) x → A x (p j) → False) :
    back A ((Equiv.swap i j).trans p) ⊂ back A p := by
  classical
  have same (x : Fin n) (xi : x ≠ i) (xj : x ≠ j) : A (p j) (p x) ↔ A (p i) (p x) := by
    constructor
    · intro h'
      exact (ht _ _ (p.injective.ne xi.symm)).mpr (hs _ h')
    · intro h'
      exact (ht _ _ (p.injective.ne xj.symm)).mpr (hr _ h')
  have same' (x : Fin n) (xi : x ≠ i) (xj : x ≠ j) : A (p x) (p j) ↔ A (p x) (p i) := by
    rw [ht _ _ (p.injective.ne xj), ht _ _ (p.injective.ne xi), same x xi xj]
  have h' := (ht _ _ (p.injective.ne ij.ne.symm)).mp h
  constructor
  · rintro ⟨x,y⟩ he
    rw [mem_back] at he ⊢
    obtain ⟨xy, e⟩ := he
    simp only [Equiv.trans_apply] at e
    refine ⟨xy, ?_⟩
    by_cases xi : x = i
    · subst x
      rw [Equiv.swap_apply_left] at e
      by_cases yj : y = j
      · subst y
        rw [Equiv.swap_apply_right] at e
        exact (h' e).elim
      rw [Equiv.swap_apply_of_ne_of_ne xy.ne.symm yj] at e
      exact (same' y xy.ne.symm yj).mp e
    by_cases xj : x = j
    · subst x
      have yi : y ≠ i := (lt_trans ij xy).ne.symm
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne yi xy.ne.symm] at e
      exact (same' y yi xy.ne.symm).mpr e
    rw [Equiv.swap_apply_of_ne_of_ne xi xj] at e
    by_cases yi : y = i
    · subst y
      rw [Equiv.swap_apply_left] at e
      exact (same x xi xj).mp e
    by_cases yj : y = j
    · subst y
      rw [Equiv.swap_apply_right] at e
      exact (same x xi xj).mpr e
    rwa [Equiv.swap_apply_of_ne_of_ne yi yj] at e
  · intro hsub
    have hn := (mem_back.mp (hsub (mem_back.mpr ⟨ij,h⟩))).2
    exact h' (by simpa using hn)

/-- All orders and all labelled input tournaments having a triangle-free
backedge order. Existence of the required arc uses the original cycle set. -/
theorem backedge_descent (hirr : ∀ i, ¬ A i i)
    (ht : ∀ i j, i ≠ j → (A i j ↔ ¬ A j i))
    (hc : ¬ ∀ i j k, A i j → A j k → A i k)
    (order : ∃ p, freeOrder A p) :
    ∃ i j, A i j ∧ (cycles (reverse A i j)).ncard < (cycles A).ncard := by
  classical
  let orders := univ.filter (freeOrder A)
  obtain ⟨p₀,h₀⟩ := order
  obtain ⟨p,hp,hm⟩ := exists_min_image orders (fun q => (back A q).card)
    ⟨p₀, mem_filter.mpr ⟨mem_univ _, h₀⟩⟩
  have hfree := (mem_filter.mp hp).2
  obtain ⟨⟨i,j⟩, he, hemax⟩ := exists_max_image (back A p)
    (fun z => z.2.val - z.1.val) (back_nonempty hirr ht hc p)
  obtain ⟨ij, h⟩ := mem_back.mp he
  have hs : ∀ x, A (p j) x → A x (p i) → False := by
    intro x
    obtain ⟨y,rfl⟩ := p.surjective x
    intro h₁ h₂
    have yi : y ≠ i := fun e => hirr _ (e ▸ h₂)
    have yj : y ≠ j := fun e => hirr _ (e ▸ h₁)
    by_cases hleft : y < i
    · have := hemax (y,j) (mem_back.mpr ⟨lt_trans hleft ij,h₁⟩)
      dsimp only at this
      omega
    by_cases hright : j < y
    · have := hemax (i,y) (mem_back.mpr ⟨lt_trans ij hright,h₂⟩)
      dsimp only at this
      omega
    exact hfree i y j (by omega) (by omega) h₁ h₂ h
  by_cases hr : ∃ x, A (p i) x ∧ A x (p j)
  · obtain ⟨x,h₁,h₂⟩ := hr
    exact ⟨_,_,h,shortcut_descent hirr ht h h₁ h₂ hs⟩
  push Not at hr
  have sub := swap_decreases ht ij h hs hr
  have good : freeOrder A ((Equiv.swap i j).trans p) := by
    intro a b c ab bc h₁ h₂ h₃
    exact hfree a b c ab bc (mem_back.mp (sub.1 (mem_back.mpr ⟨bc,h₁⟩))).2
      (mem_back.mp (sub.1 (mem_back.mpr ⟨ab,h₂⟩))).2
      (mem_back.mp (sub.1 (mem_back.mpr ⟨lt_trans ab bc,h₃⟩))).2
  exact ((card_lt_card sub).not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,good⟩))).elim

/-- The same criterion with the antecedent stated using the cycle set. -/
theorem cyclic_backedge_descent (hirr : ∀ i, ¬ A i i)
    (ht : ∀ i j, i ≠ j → (A i j ↔ ¬ A j i))
    (hc : 0 < (cycles A).ncard) (order : ∃ p, freeOrder A p) :
    ∃ i j, A i j ∧ (cycles (reverse A i j)).ncard < (cycles A).ncard := by
  refine backedge_descent hirr ht ?_ order
  intro transitive
  let _ : Trans A A A := ⟨fun {i j k} => transitive i j k⟩
  obtain ⟨_, l, _, hl, ha, _⟩ := (Set.ncard_pos (cycles_finite A)).mp hc
  match l with
  | [] | [_] => simp at hl
  | v :: w :: t =>
    let u := (w :: t).getLast (by simp)
    have hu : (v :: w :: t).getLast? = some u := by
      rw [List.getLast?_cons_cons]
      exact List.getLast?_eq_some_getLast (by simp)
    have hh : (v :: w :: t).head? = some v := rfl
    have hupl := mem_zip_rotate_one hh hu
    have steps : (v :: w :: t).IsChain A := by
      rw [isChain_iff_forall_zip_tail]
      exact fun p hp => ha p ((hupl p).mpr (Or.inl hp))
    have hvu := (List.pairwise_cons.mp steps.pairwise).1 u (List.getLast_mem _)
    have huv : A u v := ha (u, v) ((hupl _).mpr (Or.inr rfl))
    exact hirr v (transitive v u v hvu huv)

/-- Arcs whose tail belongs to B and whose head is outside B. -/
noncomputable def leaving (A : Fin n → Fin n → Prop) (B : Set (Fin n)) :
    Finset (Fin n × Fin n) := by
  classical
  exact univ.filter fun e => e.1 ∈ B ∧ e.2 ∉ B ∧ A e.1 e.2

@[simp] theorem mem_leaving {B : Set (Fin n)} {i j : Fin n} :
    (i,j) ∈ leaving A B ↔ i ∈ B ∧ j ∉ B ∧ A i j := by
  classical
  simp [leaving]

/-- The matching case of the cut theorem at every order. -/
theorem matching_descent (hirr : ∀ i, ¬ A i i)
    (ht : ∀ i j, i ≠ j → (A i j ↔ ¬ A j i)) (B : Set (Fin n))
    (size : 1 < (leaving A B).card)
    (matching : ∀ e ∈ leaving A B, ∀ f ∈ leaving A B, e ≠ f →
      e.1 ≠ f.1 ∧ e.2 ≠ f.2) :
    ∃ e ∈ leaving A B, (cycles (reverse A e.1 e.2)).ncard < (cycles A).ncard := by
  have key (u v y z) (h : (u,v) ∈ leaving A B) (g : (y,z) ∈ leaving A B)
      (hyu : A y u) : (cycles (reverse A u v)).ncard < (cycles A).ncard := by
    obtain ⟨hu,hv,uv⟩ := mem_leaving.mp h
    have hy := (mem_leaving.mp g).1
    have yv : y ≠ v := fun e => hv (e ▸ hy)
    have vy : A v y := by
      apply (ht v y yv.symm).mpr
      intro yv'
      have ne : (y,v) ≠ (u,v) := by
        intro e
        have eq : y = u := congrArg Prod.fst e
        exact hirr u (eq ▸ hyu)
      exact (matching _ (mem_leaving.mpr ⟨hy,hv,yv'⟩) _ h ne).2 rfl
    apply shortcut_descent hirr ht uv vy hyu
    intro x ux xv
    by_cases hx : x ∈ B
    · have ne : (x,v) ≠ (u,v) := by
        intro e
        have eq : x = u := congrArg Prod.fst e
        exact hirr u (eq ▸ ux)
      exact (matching _ (mem_leaving.mpr ⟨hx,hv,xv⟩) _ h ne).2 rfl
    · have ne : (u,x) ≠ (u,v) := by
        intro e
        have eq : x = v := congrArg Prod.snd e
        exact hirr v (eq ▸ xv)
      exact (matching _ (mem_leaving.mpr ⟨hu,hx,ux⟩) _ h ne).1 rfl
  obtain ⟨⟨u,v⟩,h,⟨y,z⟩,g,ne⟩ := one_lt_card.mp size
  have uy : u ≠ y := (matching _ h _ g ne).1
  by_cases huy : A u y
  · exact ⟨_,g,key y z u v g h huy⟩
  · exact ⟨_,h,key u v y z h g ((ht y u uy.symm).mpr huy)⟩

end Adam.Dense
