import Allocation

/-!
# Producing a Latin table with prescribed zero sums

A partition of the entries into centered pairs and triples and the
incidence counts are sufficient. No compatibility of the individual
packet placements is assumed. Those placements are constructed using
Hall's theorem.
-/

namespace Balance.Groups
open Finset

variable {n P T : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma size_aggregate {β : Type} [Fintype β] [DecidableEq β]
    (g : Fin n → β) (f : β → ι) (j : ι) :
    size (fun i => f (g i)) j = ∑ v, if f v = j then size g v else 0 := by
  have e (v) : ∑ i ∈ univ.filter (fun x => g x = v),
      (if f (g i) = j then (1:ℕ) else 0) = if f v = j then size g v else 0 := by
    calc
      _ = ∑ _i ∈ univ.filter (fun x => g x = v), (if f v = j then (1:ℕ) else 0) :=
        sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
      _ = _ := by split_ifs <;> simp [size]
  rw [← for_perm _ (Equiv.refl _) j]
  change ∑ i, (if f (g i) = j then (1:ℕ) else 0) = _
  rw [← sum_fiberwise univ g (fun i => if f (g i) = j then (1:ℕ) else 0)]
  simp_rw [e]

omit [Fintype ι] in
lemma aggregate_zero {β : Type} [Fintype β] [DecidableEq β]
    (g : Fin n → β) (f : β → ι) (v : Fin n → ℤ)
    (hs : ∀ l, ∑ u ∈ univ.filter (fun i => g i = l), v u = 0)
    (j : ι) : ∑ u, (if f (g u) = j then v u else 0) = 0 := by
  rw [← sum_fiberwise univ g (fun i => if f (g i) = j then v i else 0)]
  apply sum_eq_zero
  intro l _
  calc
    _ = ∑ u ∈ univ.filter (fun x => g x = l), (if f l = j then v u else 0) :=
      sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = _ := by split_ifs <;> simp [hs]

def CenteredClasses (c : Fin n → ι) (v : Fin n → ℤ) : Prop :=
  ∃ P : Layout n, ∀ i j, ∑ u ∈ univ.filter (fun k => c k = j), v (P.pos i u) = 0

theorem packets (c : Fin n → ι) (v : Fin n → ℤ)
    (g : Fin n → Fin P ⊕ Fin T)
    (hp : ∀ a, size g (.inl a) = 2)
    (ht : ∀ a, size g (.inr a) = 3)
    (hs : ∀ a, ∑ u ∈ univ.filter (fun i => g i = a), v u = 0)
    (x y : Fin n → ι → ℕ)
    (hx : ∀ i, ∑ j, x i j = P) (hy : ∀ i, ∑ j, y i j = T)
    (tx : ∀ j, ∑ i, x i j = P * size c j) (ty : ∀ j, ∑ i, y i j = T * size c j)
    (weights : ∀ i j, 2*x i j + 3*y i j = size c j) :
    CenteredClasses c v := by
  obtain ⟨a,ha⟩ := allocate c x hx tx
  obtain ⟨b,hb⟩ := allocate c y hy ty
  let f (i : Fin n) : Fin P ⊕ Fin T → ι :=
    Sum.elim (fun k => c (a k i)) (fun k => c (b k i))
  let h (i u : Fin n) := f i (g u)
  have r (i j) : size (h i) j = size c j := by
    unfold h
    rw [size_aggregate g (f i),Fintype.sum_sum_type,← weights i j,← ha,← hb,mul_sum,mul_sum]
    simp only [f,Sum.elim_inl,Sum.elim_inr,hp,ht,mul_ite,mul_one,mul_zero]
  have l (u j) : size (fun i => h i u) j = size c j := by
    unfold h
    cases g u with
    | inl k =>
      rw [← for_perm _ (Equiv.refl _) j]
      exact for_perm c (a k) j
    | inr k =>
      rw [← for_perm _ (Equiv.refl _) j]
      exact for_perm c (b k) j
  obtain ⟨R,hR⟩ := place c h r l
  refine ⟨R,fun i j => ?_⟩
  rw [sum_filter]
  have e (u) : f i (g (R.pos i u)) = c u := hR i u
  have hz := aggregate_zero g (f i) v hs j
  rw [← Equiv.sum_comp (R.pos i) (fun u => if f i (g u) = j then v u else 0)] at hz
  simpa only [e] using hz

end Balance.Groups
