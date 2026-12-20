import Magic

/-!
# Rounding a fractional bipartite incidence table

Use one copy per quota on the right of a matching. For a cell of
the incidence matrix, giving its unit to the first endpoint means
rounding up, while giving it to the second endpoint means rounding down.
-/
namespace Balance.Groups
open Finset

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {d : ℕ}

omit [DecidableEq α] in
theorem quota (a : α → β → ℕ) (b : β → ℕ) (hd : 0 < d)
    (ha : ∀ i, ∑ j, a i j = d) (hb : ∀ j, ∑ i, a i j = d * b j) :
    ∃ f : α → β, (∀ i, 0 < a i (f i)) ∧
      ∀ j, ∑ i, (if f i = j then (1:ℕ) else 0) = b j := by
  classical
  let m := Fintype.card α
  let u := Fintype.equivFin α
  have t : Fintype.card (Σ j, Fin (b j)) = m := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [mul_sum]
    simp_rw [← hb]
    rw [sum_comm]
    simp [ha,m,mul_comm]
  let v := (Fintype.equivFinOfCardEq t).symm
  let c (i : Fin m) := (v i).1
  have sz (j) : size c j = b j := by
    rw [← for_perm c (Equiv.refl _) j]
    change (∑ i : Fin m, if (v i).1 = j then (1:ℕ) else 0) = _
    rw [Equiv.sum_comp v (fun x => if x.1 = j then (1:ℕ) else 0)]
    rw [Fintype.sum_sigma]
    have u1 (x : β) : (∑ _ : Fin (b x), if x = j then (1:ℕ) else 0) =
        if x = j then b x else 0 := by split_ifs <;> simp
    simp_rw [u1]
    simp
  let x (i : Fin m) (j : β) := a (u.symm i) j
  have cs (j) : ∑ i, x i j = d * size c j := by
    unfold x
    rw [Equiv.sum_comp u.symm (fun z => a z j),hb,sz]
  obtain ⟨e,he⟩ := one_packet c x hd (fun _ => ha _) cs
  refine ⟨fun i => c (e (u i)), fun i => ?_, fun j => ?_⟩
  · simpa only [x,Equiv.symm_apply_apply] using he (u i)
  · rw [Equiv.sum_comp u (fun i => if c (e i) = j then (1:ℕ) else 0),for_perm,sz]

theorem bipartite_round (a : α → β → ℕ) (r : α → ℕ) (s : β → ℕ)
    (hd : 0 < d) (bound : ∀ i j, a i j ≤ d)
    (hr : ∀ i, ∑ j, a i j = d * r i) (hs : ∀ j, ∑ i, a i j = d * s j) :
    ∃ z : α → β → ℕ, (∀ i j, z i j ≤ 1) ∧
      (∀ i j, a i j = 0 → z i j = 0) ∧ (∀ i j, a i j = d → z i j = 1) ∧
      (∀ i, ∑ j, z i j = r i) ∧ ∀ j, ∑ i, z i j = s j := by
  let b : α ⊕ β → ℕ := Sum.elim r (fun j => Fintype.card α - s j)
  let g : α × β → α ⊕ β → ℕ := fun x =>
    Sum.elim (fun i => if x.1 = i then a x.1 x.2 else 0)
      (fun j => if x.2 = j then d - a x.1 x.2 else 0)
  have h (x) : ∑ v, g x v = d := by
    rw [Fintype.sum_sum_type]
    simp [g,Nat.add_sub_of_le (bound x.1 x.2)]
  have t (v) : ∑ x, g x v = d * b v := by
    rw [Fintype.sum_prod_type]
    cases v with
    | inl i =>
      rw [sum_comm]
      simp [g,b,hr]
    | inr j =>
      simp only [g,Sum.elim_inr,b,sum_ite_eq',mem_univ,if_true]
      rw [sum_tsub_distrib univ (fun i _ => bound i j),hs,Nat.mul_sub]
      simp [mul_comm]
  obtain ⟨f,fp,fc⟩ := quota g b hd h t
  let z (i : α) (j : β) := if f (i,j) = Sum.inl i then 1 else (0:ℕ)
  have cases' (i j) : (f (i,j) = .inl i ∧ 0 < a i j) ∨
      (f (i,j) = .inr j ∧ a i j < d) := by
    have hp := fp (i,j)
    cases hv : f (i,j) with
    | inl k =>
      rw [hv] at hp
      by_cases h1 : i = k
      · subst k
        simpa [g] using hp
      · simp [g,h1] at hp
    | inr k =>
      rw [hv] at hp
      by_cases h1 : j = k
      · subst k
        simpa [g] using hp
      · simp [g,h1] at hp
  have li (i j k) : (if f (i,j) = .inl k then 1 else (0:ℕ)) =
      if i = k then z i j else 0 := by
    rcases cases' i j with ⟨h1,_⟩|⟨h1,_⟩ <;> simp [z,h1]
  have ri (i j k) : (if f (i,j) = .inr k then 1 else (0:ℕ)) =
      if j = k then 1-z i j else 0 := by
    rcases cases' i j with ⟨h1,_⟩|⟨h1,_⟩ <;> simp [z,h1]
  have le (i j) : z i j ≤ 1 := by unfold z; split <;> omega
  refine ⟨z,le,?_,?_,?_,?_⟩
  · intro i j h0
    rcases cases' i j with ⟨_,h1⟩|⟨h1,_⟩
    · omega
    · simp [z,h1]
  · intro i j hd'
    rcases cases' i j with ⟨h1,_⟩|⟨_,h1⟩
    · simp [z,h1]
    · omega
  · intro i
    have h0 := fc (.inl i)
    rw [Fintype.sum_prod_type] at h0
    rw [sum_comm] at h0
    simpa [li,b] using h0
  · intro j
    have h0 := fc (.inr j)
    rw [Fintype.sum_prod_type] at h0
    simp [ri,b] at h0
    rw [sum_tsub_distrib univ (fun i _ => le i j)] at h0
    simp at h0
    have l1 : ∑ i, z i j ≤ Fintype.card α := by
      simpa using sum_le_sum (s:=univ) (fun i _ => le i j)
    have l2 : s j ≤ Fintype.card α := by
      apply Nat.le_of_mul_le_mul_left _ hd
      rw [← hs]
      simpa [mul_comm] using sum_le_sum (s:=univ) (fun i _ => bound i j)
    omega

end Balance.Groups
