import Direct.SixGate

/-!
# Bernoulli cell prices

All prices below are multiplied by p(1-p), so all identities are polynomial.
An interval whose endpoints have equal values is monochromatic.
-/

open Finset
namespace Direct.Six
noncomputable section
set_option maxHeartbeats 1100000

def weight (p : ℝ) (k l : ℕ) : ℝ := p^k * (1-p)^l
def bill (p : ℝ) (a : ℕ × ℕ) : ℝ := (a.1 + (a.2 : ℝ)) * weight p a.1 a.2
def cost (p : ℝ) (L : List Cell) : ℝ := ((L.map shape).map (bill p)).sum
def price (p : ℝ) (yes : Bool) (k l : ℕ) : ℝ :=
  (p*(1-p)*(k + (l : ℝ)) -
    if yes then (k-3 : ℝ)*(1-p) else (l-3 : ℝ)*p) * weight p k l
def atWord (p : ℝ) (x : Word) : ℝ := price p (gate x) x.card (6-x.card)

def points (A B : Word) : Finset Word :=
  univ.filter (fun x => A ⊆ x ∧ x ⊆ B)

theorem member {A B x : Word} : x ∈ points A B ↔ A ⊆ x ∧ x ⊆ B := by
  simp [points]

def total (p : ℝ) (A B : Word) : ℝ := ∑ x ∈ points A B, atWord p x

theorem add_price (p : ℝ) (b : Bool) (k l : ℕ) :
    price p b k (l+1) + price p b (k+1) l = price p b k l := by
  cases b <;> simp only [price,weight,Bool.false_eq_true,if_false,if_true,
    Nat.cast_add,Nat.cast_one,pow_succ] <;> ring

theorem divided {A B : Word} (i : Bit) :
    Disjoint (points A (B.erase i)) (points (insert i A) B) ∧
    points A (B.erase i) ∪ points (insert i A) B = points A B := by
  constructor
  · apply disjoint_left.mpr
    intro x h k
    exact (subset_erase.mp (member.mp h).2).2 ((member.mp k).1 (mem_insert_self _ _))
  ext x
  rw [mem_union,member,member,member,subset_erase,insert_subset_iff]
  by_cases h : i ∈ x <;> simp [h]

theorem add_total (p : ℝ) (A B : Word) (i : Bit) :
    total p A (B.erase i) + total p (insert i A) B = total p A B := by
  unfold total
  rw [← sum_union (divided i).1,(divided i).2]

theorem sizeB (B : Word) : B.card ≤ 6 := by
  simpa using card_le_univ B

theorem monochrome (p : ℝ) (A B : Word) (valid : A ⊆ B)
    (equal : gate A = gate B) :
    total p A B = price p (gate A) A.card (6-B.card) := by
  suffices ∀ d : ℕ, ∀ A B : Word, A ⊆ B → gate A = gate B →
      B.card ≤ A.card+d → total p A B = price p (gate A) A.card (6-B.card) from
    this 6 A B valid equal (by have := sizeB B; omega)
  intro d
  induction d with
  | zero =>
    intro X Y sub _ c
    have xy := eq_of_subset_of_card_le sub (show Y.card ≤ X.card by omega)
    subst Y
    have h : points X X = {X} := by
      ext u
      rw [member,mem_singleton]
      exact ⟨fun h => Subset.antisymm h.2 h.1,fun eq => eq ▸ ⟨Subset.rfl,Subset.rfl⟩⟩
    simp [total,h,atWord]
  | succ d ih =>
    intro X Y sub eq c
    by_cases same : X = Y
    · exact ih X Y sub eq (by rw [same];omega)
    obtain ⟨i,hi,hx⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,same⟩)
    have lo := subset_erase.mpr ⟨sub,hx⟩
    have up := insert_subset hi sub
    have left := endpoints eq lo (erase_subset i Y)
    have right := endpoints eq (subset_insert i X) up
    have u := card_insert_of_not_mem hx
    have v := card_erase_of_mem hi
    have pos := card_pos.mpr ⟨i,hi⟩
    have sz := sizeB Y
    rw [← add_total p X Y i, ih X (Y.erase i) lo left.symm (by omega),
      ih (insert i X) Y up (right.trans eq) (by omega), right, u,
      show 6-(Y.erase i).card = 6-Y.card+1 by omega, add_price]

theorem w_nonneg {p : ℝ} (pos : 0 ≤ p) (one : p ≤ 1) (k l : ℕ) :
    0 ≤ weight p k l :=
  mul_nonneg (pow_nonneg pos _) (pow_nonneg (sub_nonneg.mpr one) _)

theorem cell_charge (p : ℝ) (A B : Word) (sub : A ⊆ B) (eq : gate A = gate B) :
    p*(1-p) * bill p (shape (A,B)) = total p A B +
      (if gate A then (A.card-3 : ℝ)*(1-p) else ((↑(6-B.card : ℕ) : ℝ)-3)*p)
        * weight p A.card (6-B.card) := by
  rw [monochrome p A B sub eq]
  unfold bill shape price
  dsimp only
  ring

theorem lower_cell {p : ℝ} (pos : 0 ≤ p) (one : p ≤ 1)
    (A B : Word) (sub : A ⊆ B) (eq : gate A = gate B) :
    total p A B ≤ p*(1-p) * bill p (shape (A,B)) := by
  rw [cell_charge p A B sub eq]
  apply le_add_of_nonneg_right
  apply mul_nonneg _ (w_nonneg pos one _ _)
  split
  · rename_i h
    have s : (3:ℝ) ≤ ↑A.card := by exact_mod_cast (sizes A).2 h
    exact mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr one)
  · rename_i h
    have g : gate A = false := by cases u : gate A <;> simp_all
    have z := (sizes B).1 (eq.symm.trans g)
    have s : (3:ℝ) ≤ ↑(6-B.card : ℕ) := by
      exact_mod_cast (show 3 ≤ 6-B.card by omega)
    exact mul_nonneg (sub_nonneg.mpr s) pos

theorem append_cost (p : ℝ) (L R : List Cell) :
    cost p (L++R) = cost p L + cost p R := by simp [cost]

theorem charge_cons (p : ℝ) (c : Cell) (R : List Cell) :
    cost p (c::R) = bill p (shape c) + cost p R := by simp [cost]

end
end Direct.Six
