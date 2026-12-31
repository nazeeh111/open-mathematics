import Direct.PolyFlip

/-! Arithmetic of Boolean functions written as sums of terms of small support. -/

open Finset Direct.PolyFlip
namespace Direct.PolySign

variable {I T : Type} {d e : ℕ} {p q : (I → Bool) → ℝ}

theorem degree_mono (hp : DegreeLE d p) (h : d ≤ e) : DegreeLE e p := by
  obtain ⟨U, s, f, eq, hs⟩ := hp
  refine ⟨U, s, f, eq, ?_⟩
  intro u hu
  obtain ⟨S, small, dep⟩ := hs u hu
  exact ⟨S, small.trans h, dep⟩

theorem degree_depends (S : Finset I) (hs : S.card ≤ d)
    (dep : ∀ x y : I → Bool, (∀ i ∈ S, x i = y i) → p x = p y) : DegreeLE d p := by
  exact ⟨Unit, {()}, fun _ => p, fun _ => (sum_singleton _ _).symm,
    fun _ _ => ⟨S, hs, dep⟩⟩

theorem degree_const (c : ℝ) : DegreeLE d (fun _ : I → Bool => c) :=
  degree_depends ∅ (Nat.zero_le _) (fun _ _ _ => rfl)

/-- The disjoint sum keeps distinct terms even when their supports coincide. -/
theorem degree_add (hp : DegreeLE d p) (hq : DegreeLE d q) :
    DegreeLE d (fun x => p x + q x) := by
  obtain ⟨U, s, f, ep, hs⟩ := hp
  obtain ⟨V, t, g, eq, ht⟩ := hq
  refine ⟨U ⊕ V, s.disjSum t, Sum.elim f g, ?_, ?_⟩
  · intro x
    exact (congrArg₂ (· + ·) (ep x) (eq x)).trans
      (sum_disj_sum s t (fun a => Sum.elim f g a x)).symm
  · rintro (u | v) h
    · exact hs u (inl_mem_disjSum.mp h)
    · exact ht v (inr_mem_disjSum.mp h)

/-- Each term of a product only reads the union of two supports. -/
theorem degree_mul (hp : DegreeLE d p) (hq : DegreeLE e q) :
    DegreeLE (d + e) (fun x => p x * q x) := by
  classical
  obtain ⟨U, s, f, ep, hs⟩ := hp
  obtain ⟨V, t, g, eq, ht⟩ := hq
  refine ⟨U × V, s ×ˢ t, fun a x => f a.1 x * g a.2 x, ?_, ?_⟩
  · intro x
    simp only [ep, eq, sum_mul_sum, sum_product]
  · rintro ⟨u, v⟩ h
    obtain ⟨hu, hv⟩ := mem_product.mp h
    obtain ⟨S, smallS, depS⟩ := hs u hu
    obtain ⟨T, smallT, depT⟩ := ht v hv
    refine ⟨S ∪ T, (card_union_le _ _).trans (Nat.add_le_add smallS smallT), ?_⟩
    intro x y agree
    exact congrArg₂ (· * ·) (depS x y fun i hi => agree i (mem_union_left _ hi))
      (depT x y fun i hi => agree i (mem_union_right _ hi))

theorem degree_const_mul (c : ℝ) (hp : DegreeLE d p) :
    DegreeLE d (fun x => c * p x) := by
  simpa only [Nat.zero_add] using degree_mul (degree_const (d := 0) c) hp

theorem degree_sub (hp : DegreeLE d p) (hq : DegreeLE d q) :
    DegreeLE d (fun x => p x - q x) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using degree_add hp (degree_const_mul (-1) hq)

theorem degree_sum (s : Finset T) (f : T → (I → Bool) → ℝ)
    (hf : ∀ t ∈ s, DegreeLE d (f t)) :
    DegreeLE d (fun x => ∑ t ∈ s, f t x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact degree_const 0
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact degree_add (hf a (mem_insert_self _ _)) (ih fun t ht => hf t (mem_insert_of_mem ht))

theorem degree_prod (s : Finset T) (f : T → (I → Bool) → ℝ)
    (hf : ∀ t ∈ s, DegreeLE d (f t)) :
    DegreeLE (s.card * d) (fun x => ∏ t ∈ s, f t x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact degree_const 1
  | @insert a s ha ih =>
    simp only [prod_insert ha, card_insert_of_not_mem ha, Nat.succ_mul]
    rw [Nat.add_comm]
    exact degree_mul (hf a (mem_insert_self _ _)) (ih fun t ht => hf t (mem_insert_of_mem ht))

theorem degree_pow (n : ℕ) (hp : DegreeLE d p) :
    DegreeLE (n * d) (fun x => p x ^ n) := by
  simpa only [card_range, prod_const] using
    degree_prod (range n) (fun _ => p) (fun _ _ => hp)

end Direct.PolySign
