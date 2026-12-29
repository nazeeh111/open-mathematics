import WangYang
import Duality

/-!
# From a labelled family to a list and back to selected copies

Zero vectors can be removed before testing subspaces. Repeated vectors
retain their distinct labels. A projection may create further zeros, and
we check the subspace counts again after filtering those out. In the
reverse direction, an exponent at a list position selects that many
different copies of the original label.
-/

noncomputable section
open scoped Classical
open AJT MvPolynomial

namespace AJT.Graded

variable {J : Type} [Fintype J] {r : ℕ}

/-- Enumerate the labels carrying nonzero vectors. -/
def asList (E : J → Fin r → ZMod 5) : List (Fin r → ZMod 5) :=
  List.ofFn (fun i => E ((Fintype.equivFin {j // E j ≠ 0}).symm i).val)

theorem asList_ne (E : J → Fin r → ZMod 5) : ∀ e ∈ asList E, e ≠ 0 := by
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
  exact ((Fintype.equivFin {j // E j ≠ 0}).symm i).property

private theorem count_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (P : α → Prop)
    [DecidablePred P] :
    ((List.ofFn f).filter (fun x => decide (P x))).length =
      (Finset.univ.filter (fun i => P (f i))).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ]
    by_cases h : P (f 0) <;> simp [h, ih]

/-- Subspace counts record labels with multiplicity. -/
theorem z_asList (E : J → Fin r → ZMod 5)
    (U : Submodule (ZMod 5) (Fin r → ZMod 5)) :
    z (asList E) U = (Finset.univ.filter (fun i => E i ∉ U)).card := by
  rw [z, asList, count_ofFn]
  let e := (Fintype.equivFin {j // E j ≠ 0}).symm
  apply Finset.card_bij (fun i _ => (e i).val)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i _ k _ h
    exact e.injective (Subtype.ext h)
  · intro j hj
    have hu := (Finset.mem_filter.mp hj).2
    have hn : E j ≠ 0 := by
      intro hz
      exact hu (hz.symm ▸ U.zero_mem)
    let k : {j // E j ≠ 0} := ⟨j, hn⟩
    refine ⟨e.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change E (e (e.symm k)).val ∉ U
      rw [e.apply_symm_apply]
      exact hu
    · exact congrArg Subtype.val (e.apply_symm_apply k)

/-- Projecting away the last coordinate preserves the count against
the preimage subspace, including any labels killed by projection. -/
theorem z_projection (E : J → Fin (r+1) → ZMod 5)
    (U : Submodule (ZMod 5) (Fin r → ZMod 5)) :
    z (((asList E).map (S r)).filter (fun w => decide (w ≠ 0))) U =
      (Finset.univ.filter (fun i => (fun j : Fin r => E i j.castSucc) ∉ U)).card := by
  trans z (asList E) (U.comap (S r))
  · rw [z, z, List.filter_filter, List.filter_map, List.length_map]
    apply congrArg List.length
    apply List.filter_congr
    intro x _
    by_cases h : S r x = 0 <;> simp [Function.comp_apply, Submodule.mem_comap, h]
  · exact z_asList E (U.comap (S r))

private def position (E : J → Fin r → ZMod 5) :
    Fin (asList E).length ≃ {j // E j ≠ 0} :=
  (finCongr (by simp [asList])).trans (Fintype.equivFin _).symm

private theorem get_asList (E : J → Fin r → ZMod 5) (i : Fin (asList E).length) :
    (asList E).get i = E (position E i).val := by
  rw [List.get_eq_getElem]
  unfold asList
  rw [List.getElem_ofFn]
  rfl

/-- Each occurrence maps to its original label and its own copy number. -/
private def copiesOf (E : J → Fin r → ZMod 5) (s : Fin (asList E).length → ℕ)
    (hs : ∀ i, s i ≤ 3) : (Σ i, Fin (s i)) ↪ J × Fin 3 where
  toFun a := ((position E a.1).val, Fin.castLE (hs a.1) a.2)
  inj' := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have hij : i = j := (position E).injective (Subtype.ext (congrArg Prod.fst h))
    subst j
    have hab : a = b := Fin.ext (congrArg (fun x : J × Fin 3 => x.2.val) h)
    subst b
    rfl

attribute [local instance] AJT.WangYang.primeFive

/-- Relabelling preserves both the number of factors and the whole polynomial. -/
theorem indexed_product (E : J → Fin r → ZMod 5)
    (s : Fin (asList E).length → ℕ) (hs : ∀ i, s i ≤ 3) :
    ∃ t : Finset (J × Fin 3), t.card = ∑ i, s i ∧
      (∏ i ∈ t, AJT.WangYang.lin (E i.1)) =
        ∏ i, (V ((asList E).get i)) ^ s i := by
  refine ⟨Finset.univ.map (copiesOf E s hs), ?_, ?_⟩
  · simp only [Finset.card_map, Finset.card_univ, Fintype.card_sigma, Fintype.card_fin]
  · rw [Finset.prod_map, Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro i _
    change (∏ _ : Fin (s i), AJT.WangYang.lin (E (position E i).val)) = _
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, get_asList]
    rfl

theorem indexed [DecidableEq J] (E : J → Fin r → ZMod 5)
    (s : Fin (asList E).length → ℕ) (hs : ∀ i, s i ≤ 3)
    (h : coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin r => 4))
      (∏ i, (V ((asList E).get i)) ^ s i) ≠ 0) :
    ∃ t : Finset (J × Fin 3), coeff (AJT.WangYang.fours (Fin r))
      (∏ i ∈ t, AJT.WangYang.lin (E i.1)) ≠ 0 := by
  obtain ⟨t, _, he⟩ := indexed_product E s hs
  refine ⟨t, ?_⟩
  rw [he]
  exact h

#print axioms asList_ne
#print axioms z_asList
#print axioms z_projection
#print axioms indexed_product
#print axioms indexed
end AJT.Graded
end
