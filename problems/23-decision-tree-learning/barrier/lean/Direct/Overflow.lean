import Direct.Inspect
import Direct.LengthFees

/-! A tail estimate for the number of distinct reads outside a bucket.
Intervals may overlap. The event used for a fixed length vector checks
the total number of zeros in the union, without conditioning on a path. -/

open Finset Direct.Slots UniformBarrier
open scoped Classical
noncomputable section

namespace Direct.Windows

variable {m : ℕ} [NeZero (m+m)]

def panel (W : Finset (Pos m)) (h : W → Fin (m+m+1)) :=
  univ.biUnion fun p : W => arc p.val (h p).val

def rate (W : Finset (Pos m)) (h : W → Fin (m+m+1)) :=
  62*(m+m) + 3*Fintype.card W + ∑ p : W, (h p).val / 4

def excess (W : Finset (Pos m)) (h : W → Fin (m+m+1)) :=
  univ.filter fun x : Input (Pos m) =>
    8*rate W h + 32*(holes x (panel W h)).card ≤ 7*(panel W h).card

theorem panel_cost (W : Finset (Pos m)) (h : W → Fin (m+m+1)) :
    2^rate W h * (excess W h).card ≤ Fintype.card (Input (Pos m)) := by
  rcases eq_empty_or_nonempty (excess W h) with emp|ne
  · simp [emp]
  obtain ⟨y,hy,high⟩ := exists_max_image _ (fun x => (holes x (panel W h)).card) ne
  exact dense _ (panel W h) (b := (holes y (panel W h)).card) (mem_filter.mp hy).2 high

theorem mark {W D : Finset (Pos m)} (sub : D ⊆ W)
    (x : Input (Pos m)) :
    ∃ h : W → Fin (m+m+1), panel W h = D.biUnion (seen x) ∧
      (∑ p : W, (h p).val) = ∑ p ∈ D, reach x p := by
  let a := fun p : Pos m => if p ∈ D then reach x p else 0
  have small (p : Pos m) : a p < m+m+1 := by
    unfold a
    have := limit x p
    split <;> omega
  let h := fun p : W => (⟨a p, small p⟩ : Fin (m+m+1))
  refine ⟨h,?_,?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨p,_,he⟩ := mem_biUnion.mp hz
      by_cases yes : p.val ∈ D
      · have e : (h p).val = reach x p := if_pos yes
        rw [e] at he
        exact mem_biUnion.mpr ⟨_,yes,he⟩
      have e : (h p).val = 0 := if_neg yes
      rw [e] at he
      simp [arc] at he
    intro hz
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp hz
    refine mem_biUnion.mpr ⟨⟨p,sub hp⟩,mem_univ _,?_⟩
    have e : (h ⟨p,sub hp⟩).val = reach x p := if_pos hp
    rw [e]
    exact he
  change (∑ p : W, a p.val) = _
  have eq : (W.filter fun p => p ∈ D) = D := by
    ext i
    exact ⟨fun hi => (mem_filter.mp hi).2,fun hi => mem_filter.mpr ⟨sub hi,hi⟩⟩
  have e : (∑ p : W, a p.val) = ∑ p ∈ W, a p := by
    simpa using sum_attach W a
  rw [e]
  unfold a
  rw [← sum_filter,eq]

theorem spill_witness {W : Finset (Pos m)} (small : W.card ≤ 6*(m+m)) (x : Input (Pos m))
    (over : 1000*(m+m) < (W.biUnion (seen x)).card) :
    ∃ h : W → Fin (m+m+1), x ∈ excess W h := by
  obtain ⟨D,sub,sep,bound⟩ := pack W (reach x)
  obtain ⟨h,hull,cost⟩ := mark sub x
  refine ⟨h,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  have total : (panel W h).card = ∑ p ∈ D, reach x p := by
    rw [hull,card_biUnion (t := seen x) sep]
    exact sum_congr rfl (fun p _ => length_eq x p)
  have zero : 64*(holes x (panel W h)).card ≤ (panel W h).card + D.card*64 := by
    rw [total,hull,holes_many]
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [Finset.mul_sum]
    have hsum := sum_le_sum (s := D) (fun p _ => spent x p)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hsum
    exact hsum
  have scaled : 4 * (∑ p : W, (h p).val/4) ≤ ∑ p ∈ D, reach x p := by
    rw [← cost,Finset.mul_sum]
    exact sum_le_sum (fun p _ => by omega)
  have ds := card_le_card sub
  have big := lt_of_lt_of_le over bound
  unfold rate
  rw [Fintype.card_coe]
  omega

theorem spill (W : Finset (Pos m)) (small : W.card ≤ 6*(m+m)) :
    2^(62*(m+m)) * (univ.filter fun x : Input (Pos m) =>
      1000*(m+m) < (W.biUnion (seen x)).card).card ≤ Fintype.card (Input (Pos m)) :=
  price_union _ (excess W)
    (fun x hx => spill_witness small x (mem_filter.mp hx).2) (panel_cost W)

end Direct.Windows
