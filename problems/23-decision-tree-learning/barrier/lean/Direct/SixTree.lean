import Direct.SixPartition

/-!
# Every tree pays for two compulsory leaves

Follows arbitrary fresh, exact trees. Only the two answers along each
of the all-zero and all-one initial segments will be prescribed.
-/

open Finset
namespace Direct.Six
noncomputable section
set_option maxHeartbeats 1500000
open Tree

variable {p : ℝ} {A B : Word}

/-- A bound valid on every possible leaf containing x can be charged
along the unique path of x. -/
def Extra (p r : ℝ) (x A B : Word) : Prop :=
  ∀ L U : Word, A ⊆ L → L ⊆ x → x ⊆ U → U ⊆ B → gate L = gate U →
    total p L U + r ≤ p*(1-p)*bill p (shape (L,U))

theorem plain {t : Tree} (pos : 0 < p) (one : p < 1)
    (sub : A ⊆ B) (ok : t.valid A B = true) :
    total p A B ≤ p*(1-p)*cost p (t.parts A B) := by
  induction t generalizing A B with
  | leaf =>
    have eq : gate A = gate B := by simpa [Tree.valid] using ok
    simpa [Tree.parts,cost] using lower_cell pos.le one.le A B sub eq
  | ask i u v left right =>
    obtain ⟨hi,ha,lo,up⟩ := branches ok
    rw [Tree.parts,append_cost,mul_add,← add_total p A B i]
    exact add_le_add (left (subset_erase.mpr ⟨sub,ha⟩) lo) (right (insert_subset hi sub) up)

theorem charged {t : Tree} (pos : 0 < p) (one : p < 1) (ok : t.valid A B = true)
    {x : Word} (l : A ⊆ x) (h : x ⊆ B) {r : ℝ} (extra : Extra p r x A B) :
    total p A B + r ≤ p*(1-p)*cost p (t.parts A B) := by
  induction t generalizing A B with
  | leaf =>
    have eq : gate A = gate B := by simpa [Tree.valid] using ok
    simpa [Tree.parts,cost] using extra A B Subset.rfl l h Subset.rfl eq
  | ask i u v left right =>
    obtain ⟨hi,ha,lo,up⟩ := branches ok
    have sub := Subset.trans l h
    rw [Tree.parts,append_cost,mul_add,← add_total p A B i]
    by_cases hx : i ∈ x
    · rw [add_assoc]
      exact add_le_add (plain pos one (subset_erase.mpr ⟨sub,ha⟩) lo)
        (right up (insert_subset hx l) h
          (fun L U a => extra L U (Subset.trans (subset_insert i A) a)))
    rw [add_right_comm]
    exact add_le_add (left lo l (subset_erase.mpr ⟨h,hx⟩)
      (fun L U a b c d => extra L U a b c (Subset.trans d (erase_subset _ _))))
      (plain pos one (insert_subset hi sub) up)

theorem missed {i j : Bit} (ne : i ≠ j) :
    ∃ x : Word, x.card = 2 ∧ i ∉ x ∧ j ∉ x ∧ gate x = false ∧
      ∀ z : Word, x ⊆ z → i ∉ z → j ∉ z → gate z = false → z = x := by
  obtain ⟨x,size,ni,nj,col,fac⟩ := two_pins i j ne
  refine ⟨x,size,ni,nj,col,?_⟩
  intro z sub zi zj hz
  by_contra no
  obtain ⟨d,hd,c⟩ := (show ∃ d ∈ facets, z ⊆ d from by simpa [gate] using hz)
  have small := (sizes d).1 (by
    simp only [gate,Bool.not_eq_false',decide_eq_true_eq]
    exact ⟨d,hd,Subset.rfl⟩)
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm no⟩)
  have eq := eq_of_subset_of_card_le c (show d.card ≤ z.card by omega)
  subst d
  exact (fac z hd sub).elim zi zj

theorem small_power {x : ℝ} (pos : 0 < x) (one : x < 1) {u : ℕ} (hu : u ≤ 2) :
    x^2 ≤ x^u := by
  have a := mul_le_mul_of_nonneg_left one.le pos.le
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl|rfl|rfl
  · simpa [pow_two] using (le_trans (show x*x ≤ x by simpa using a) one.le)
  · simpa [pow_two] using a
  exact le_rfl

theorem zero_extra (pos : 0 < p) (one : p < 1) {i j : Bit} (ne : i ≠ j) :
    ∃ x : Word, x ⊆ (univ.erase i).erase j ∧
      Extra p (p^3*(1-p)^4) x ∅ ((univ.erase i).erase j) := by
  obtain ⟨x,n,ni,nj,col,top⟩ := missed ne
  refine ⟨x,subset_erase.mpr ⟨subset_erase.mpr ⟨subset_univ _,ni⟩,nj⟩,?_⟩
  intro L U _ l h inside eq
  have lower := (endpoints eq l h).symm.trans col
  obtain ⟨sub,u⟩ := subset_erase.mp inside
  have fix := top U h (subset_erase.mp sub).2 u (eq.symm.trans lower)
  subst U
  rw [cell_charge p L x (Subset.trans l h) eq,lower,n]
  apply add_le_add le_rfl
  have s := small_power pos one ((card_le_card l).trans n.le)
  calc
    _ = p * (p^2 * (1-p)^4) := by ring
    _ ≤ p * (p^L.card * (1-p)^4) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right s (pow_nonneg (sub_nonneg.mpr one.le) _)) pos.le
    _ = _ := by norm_num [weight]

theorem one_extra (pos : 0 < p) (one : p < 1) {i j : Bit} (ne : i ≠ j) :
    ∃ x : Word, insert j ({i} : Word) ⊆ x ∧
      Extra p ((1-p)^3*p^4) x (insert j {i}) univ := by
  obtain ⟨x,n,ni,nj,col,top⟩ := missed ne
  have c : (xᶜ : Word).card = 4 := by simp [card_compl,n]
  have good : gate xᶜ = true := by simp [symmetric,col]
  refine ⟨xᶜ,insert_subset (mem_compl.mpr nj) (singleton_subset_iff.mpr (mem_compl.mpr ni)),?_⟩
  intro L U inc l h _ eq
  have lower := (endpoints eq l h).symm.trans good
  have sub : x ⊆ Lᶜ := by
    intro z hz
    exact mem_compl.mpr (fun hz' => mem_compl.mp (l hz') hz)
  have ix : i ∈ L := inc (mem_insert_of_mem (mem_singleton_self i))
  have jx : j ∈ L := inc (mem_insert_self _ _)
  have fix : Lᶜ = x := top Lᶜ sub (fun d => mem_compl.mp d ix) (fun d => mem_compl.mp d jx)
    (by simp [symmetric,lower])
  have e : L = xᶜ := by rw [← fix, compl_compl]
  subst L
  rw [cell_charge p xᶜ U (Subset.trans l h) eq,good,c]
  apply add_le_add le_rfl
  have u := card_le_card h
  have s := small_power (sub_pos.mpr one) (sub_lt_self (1:ℝ) pos)
    (show 6-U.card ≤ 2 by omega)
  calc
    _ = (1-p) * (p^4 * (1-p)^2) := by ring
    _ ≤ (1-p) * (p^4 * (1-p)^(6-U.card)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left s (pow_nonneg pos.le _)) (sub_nonneg.mpr one.le)
    _ = _ := by norm_num [weight]

theorem after_zero (pos : 0 < p) (one : p < 1) (i : Bit) {t : Tree}
    (ok : t.valid ∅ (univ.erase i) = true) :
    total p ∅ (univ.erase i) + p^3*(1-p)^4 ≤ p*(1-p)*cost p (t.parts ∅ (univ.erase i)) := by
  cases t with
  | leaf =>
    have neg : gate ∅ = false := by decide +kernel
    simp [Tree.valid,(one_pin i).1,neg] at ok
  | ask j u v =>
    obtain ⟨hi,_,lo,up⟩ := branches ok
    obtain ⟨x,h,bonus⟩ := zero_extra pos one (Ne.symm (mem_erase.mp hi).1)
    rw [Tree.parts,append_cost,mul_add,← add_total p ∅ (univ.erase i) j,add_right_comm]
    exact add_le_add (charged pos one lo (empty_subset _) h bonus)
      (plain pos one (insert_subset hi (empty_subset _)) up)

theorem after_one (pos : 0 < p) (one : p < 1) (i : Bit) {t : Tree}
    (ok : t.valid {i} univ = true) :
    total p {i} univ + (1-p)^3*p^4 ≤ p*(1-p)*cost p (t.parts {i} univ) := by
  cases t with
  | leaf =>
    have yes : gate univ = true := by decide +kernel
    simp [Tree.valid,(one_pin i).2,yes] at ok
  | ask j u v =>
    obtain ⟨_,free,lo,up⟩ := branches ok
    have diff : i ≠ j := fun e => free (mem_singleton.mpr e.symm)
    obtain ⟨x,h,bonus⟩ := one_extra pos one diff
    rw [Tree.parts,append_cost,mul_add,← add_total p {i} univ j,add_assoc]
    exact add_le_add (plain pos one (subset_erase.mpr ⟨subset_univ _,free⟩) lo)
      (charged pos one up h (subset_univ _) bonus)

theorem tree_bound (pos : 0 < p) (one : p < 1) {t : Tree} (ok : t.valid ∅ univ = true) :
    optimum p + (p*(1-p))^2 ≤ cost p (t.parts ∅ univ) := by
  cases t with
  | leaf =>
    have diff : gate ∅ ≠ gate univ := by decide +kernel
    simp [Tree.valid,diff] at ok
  | ask i u v =>
    obtain ⟨_,_,lo,up⟩ := branches ok
    have h := add_le_add (after_zero pos one i lo) (after_one pos one i up)
    apply le_of_mul_le_mul_left _ (mul_pos pos (sub_pos.mpr one))
    rw [Tree.parts,append_cost,mul_add,mul_add]
    refine le_trans (le_of_eq ?_) h
    rw [← full_price,← add_total p ∅ univ i]
    simp only [insert_empty_eq]
    ring

theorem tree_cost (p : ℝ) :
    cost p (witness.parts ∅ univ) = optimum p + (p*(1-p))^2 := by
  unfold cost
  rw [tree_shape]
  norm_num [List.map,List.sum,bill,weight,optimum]
  ring

end
end Direct.Six
