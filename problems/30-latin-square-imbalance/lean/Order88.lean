import Order88Check

/-! The weighted dual inequality for all 89 shifts. Only the row labels
are cyclic. The actual position table can be an arbitrary Latin square. -/

namespace Balance.Adjacent
open Finset

/-- In each symbol column, e records the relabeling of rows in the
exponent coordinate. Translations and reflected translations both
satisfy this property. -/
def Signed (e : Equiv.Perm R) : Prop :=
  ∀ i j, e j - e i = j - i ∨ e j - e i = -(j - i)

lemma translations (a : R) : Signed (Equiv.addLeft a) := by
  intro i j
  left
  change a+j-(a+i) = j-i
  exact add_sub_add_left_eq_sub _ _ _

lemma reflected_translations (e : Equiv.Perm R) (a : R) (he : ∀ i, e i = a-i) : Signed e := by
  intro i j
  right
  rw [he, he, sub_sub_sub_cancel_left, neg_sub]

def WithinOne (P : Layout 88) (b : ℕ) : Prop :=
  ∃ labels : Equiv.Perm R, ∀ s, ∃ e : Equiv.Perm R, Signed e ∧
    ((∀ i, |((P.pos (labels (e i)) s).val : ℤ) - profile b i.val| ≤ 1) ∨
     (∀ i, |(87 : ℤ) - (P.pos (labels (e i)) s).val - profile b i.val| ≤ 1))

private def flip : Equiv.Perm R where
  toFun i := ⟨87 - i.val, by omega⟩
  invFun i := ⟨87 - i.val, by omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv i := by ext; dsimp; omega

theorem tested_case {P : Layout 88} {b : ℕ} (cert : check b = true) (h : WithinOne P b) :
    4*(88 : ℚ)*87/9 + 228 ≤ P.imbalance := by
  simp only [check, Bool.and_eq_true, Cyclic.all_iff, Nat.ble_eq,
    Nat.beq_eq] at cert
  obtain ⟨⟨⟨hk,hd⟩,hh⟩,hc⟩ := cert
  have hf (i : R) : profile b i.val < 88 := by
    have : profile b i.val + 1 ≤ 88 := (hh i.val i.isLt).1.1.1.1
    omega
  let F : R → R := fun i => ⟨profile b i.val, hf i⟩
  have inj : Function.Injective F := by
    intro i j h'
    have he : profile b i.val = profile b j.val := congrArg Fin.val h'
    apply Fin.ext
    rw [← (hh i.val i.isLt).1.1.1.2, ← (hh j.val j.isLt).1.1.1.2, he]
  let f := Equiv.ofBijective F (Finite.injective_iff_bijective.mp inj)
  have fv (i : R) : (f i).val = profile b i.val := rfl
  have hn (d : R) : weight b d.val = weight b (-d).val := by
    have hkey : key b d.val = key b (-d).val := (hh d.val d.isLt).1.1.2
    unfold weight
    rw [hkey]
  obtain ⟨labels, h⟩ := h
  apply dual P labels f (priceGrid b) (factor b) (fun u => (fee b u : ℤ)) (by omega)
  · intro i j
    unfold priceGrid
    rw [hn (j-i), neg_sub]
  · intro i
    simp [priceGrid, weight, hd]
  · intro i j
    have hlow : 2048 ≤ key b (j-i).val + 2*factor b := (hh (j-i).val (j-i).isLt).1.2
    have hhigh : key b (j-i).val ≤ 2048 + 4*factor b := (hh (j-i).val (j-i).isLt).2
    unfold priceGrid weight
    omega
  · simp_rw [fv]
    exact tested_bound b hf hc
  · intro s
    obtain ⟨e,he,hy⟩ := h s
    have hz (i j : R) : priceGrid b (e i) (e j) = priceGrid b i j := by
      unfold priceGrid
      rcases he i j with h' | h'
      · rw [h']
      · rw [h']
        exact (hn (j-i)).symm
    let g := (e.trans labels).trans (Equiv.ofBijective _ (P.col s))
    rcases hy with hy | hy
    · exact ⟨e,g,hy,hz,fun _ _ => rfl⟩
    · refine ⟨e,g.trans flip,?_,hz,?_⟩
      · intro i
        have hi := hy i
        change |((87 - (P.pos (labels (e i)) s).val : ℕ) : ℤ) - profile b i.val| ≤ 1
        rw [abs_eq_max_neg] at hi ⊢
        omega
      · intro i j
        change _ = |((87 - (P.pos (labels (e i)) s).val : ℕ) : ℤ) -
            ((87 - (P.pos (labels (e j)) s).val : ℕ) : ℤ)|
        simp only [abs_eq_max_neg]
        omega

theorem one_place {P : Layout 88} {b : ℕ} (hb : b < 89) (h : WithinOne P b) :
    4*(88 : ℚ)*87/9 + 228 ≤ P.imbalance :=
  tested_case ((Cyclic.all_iff check 89).mp all_checks b hb) h

end Balance.Adjacent
