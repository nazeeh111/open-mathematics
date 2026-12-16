import CyclicGeometry
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ModEq

/-! Weighted cell counts. We do not assume any periodicity of a packing. -/
namespace PalletLoading.Lines
open Finset

def axis (x w : ℕ) : Finset ℕ := (range w).image (x + ·)

theorem axis_mem {x w z : ℕ} : z ∈ axis x w ↔ x ≤ z ∧ z < x + w := by
  simp only [axis, mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨z-x, by omega, by omega⟩

@[simp] theorem axis_card (x w : ℕ) : (axis x w).card = w := by
  rw [axis, card_image_of_injective _ (show Function.Injective (x+·) from fun _ _ h => Nat.add_left_cancel h), card_range]

def res (m r : ℕ) (U : Finset ℕ) : Finset ℕ := U.filter (fun z => z % m = r)

theorem one_hit (x m r : ℕ) (hr : r < m) : (res m r (axis x m)).card = 1 := by
  have hm : 0 < m := by omega
  obtain ⟨u, hu, e⟩ : ∃ u, x ≤ u ∧ u < x+m ∧ u%m = r := by
    have he := Nat.div_add_mod x m
    have hlt := Nat.mod_lt x hm
    by_cases h : x % m ≤ r
    · refine ⟨m*(x/m)+r, by omega, by omega, ?_⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    · refine ⟨m*(x/m+1)+r, ?_, ?_, ?_⟩
      · rw [Nat.mul_add, Nat.mul_one]
        omega
      · rw [Nat.mul_add, Nat.mul_one]
        omega
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rw [card_eq_one]
  refine ⟨u, ?_⟩
  ext v
  simp only [res,mem_filter,axis_mem,mem_singleton]
  constructor
  · rintro ⟨hv,hmod⟩
    have eu := Nat.div_add_mod u m
    have ev := Nat.div_add_mod v m
    have step (i j : ℕ) (h : i < j) : m*i+m ≤ m*j := by
      simpa only [Nat.mul_succ] using Nat.mul_le_mul_left m (show i+1 ≤ j from h)
    rcases lt_trichotomy (u/m) (v/m) with h|h|h
    · have := step _ _ h
      omega
    · rw [h] at eu
      omega
    · have := step _ _ h
      omega
  · rintro rfl
    exact ⟨⟨hu,e.1⟩,e.2⟩

structure Box where
  x : ℕ
  y : ℕ
  w : ℕ
  h : ℕ

def Box.xs (q : Box) := axis q.x q.w
def Box.ys (q : Box) := axis q.y q.h
def Box.cells (q : Box) := q.xs ×ˢ q.ys

@[simp] theorem Box.size (q : Box) : q.cells.card = q.w*q.h := by
  simp [Box.cells,Box.xs,Box.ys]

def mark (m r z : ℕ) : ℤ := 1 - if z%m=r then (m : ℤ) else 0

def charge (m r s : ℕ) (v : ℕ × ℕ) : ℤ := mark m r v.1 * mark m s v.2

theorem mark_sum (m r : ℕ) (S : Finset ℕ) :
    ∑ i ∈ S, mark m r i = (S.card : ℤ) - m * (res m r S).card := by
  simp only [mark,sum_sub_distrib]
  rw [← sum_filter]
  simp [res, mul_comm]

theorem box_charge (m r s : ℕ) (q : Box) :
    ∑ z ∈ q.cells, charge m r s z =
    ((q.w : ℤ) - m*(res m r q.xs).card) * ((q.h : ℤ) - m*(res m s q.ys).card) := by
  unfold Box.cells
  rw [sum_product]
  simp only [charge,← mul_sum, ← sum_mul, mark_sum, Box.xs, Box.ys, axis_card]

theorem zero_charge (m r s : ℕ) (hr : r < m) (hs : s < m) (q : Box)
    (h : q.w = m ∨ q.h = m) : ∑ z ∈ q.cells, charge m r s z = 0 := by
  rw [box_charge]
  rcases h with e|e
  · simp [Box.xs, e, one_hit q.x m r hr]
  · simp [Box.ys, e, one_hit q.y m s hs]

variable {n : ℕ}
def cover (B : Fin n → Box) := univ.biUnion (fun i => (B i).cells)
def board (W H : ℕ) : Box := ⟨0,0,W,H⟩
def missing (B : Fin n → Box) (W H : ℕ) := (board W H).cells \ cover B

structure Good (B : Fin n → Box) (W H a b : ℕ) : Prop where
  dir : ∀ i, ((B i).w=a ∧ (B i).h=b) ∨ ((B i).w=b ∧ (B i).h=a)
  xL : ∀ i, (B i).xs ⊆ axis 0 W
  yL : ∀ i, (B i).ys ⊆ axis 0 H
  sep : ∀ i j, i ≠ j → Disjoint (B i).cells (B j).cells

theorem integer_boxes {W H a b : ℕ} (h : RealPacks W H a b n) :
    ∃ B : Fin n → Box, Good B W H a b := by
  obtain ⟨w,h,hor,hfit⟩ := h
  obtain ⟨x,y,hxy⟩ := (real_packing_iff_integer _ _ w h).mp hfit
  let B := fun i => Box.mk (x i).toNat (y i).toNat (w i).toNat (h i).toNat
  change (∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ x i + w i ≤ (W : ℤ) ∧ y i + h i ≤ (H : ℤ)) ∧
    (∀ i j, i ≠ j → x i + w i ≤ x j ∨ x j + w j ≤ x i ∨
      y i + h i ≤ y j ∨ y j + h j ≤ y i) at hxy
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    have := hor i
    dsimp [B]
    omega
  · intro i z hz
    have hi := hxy.1 i
    simp only [B,Box.xs,axis_mem] at hz ⊢
    have := hor i
    omega
  · intro i z hz
    have hi := hxy.1 i
    have := hor i
    simp only [B,Box.ys,axis_mem] at hz ⊢
    omega
  · intro i j hne
    rw [disjoint_left]
    intro z hzi hzj
    have hi := hxy.1 i
    have hj := hxy.1 j
    have hij := hxy.2 i j hne
    have oi := hor i
    have oj := hor j
    simp only [B,Box.cells,Box.xs,Box.ys,mem_product,axis_mem] at hzi hzj
    omega

variable {W H a b m K : ℕ} {B : Fin n → Box}

theorem Good.sub (g : Good B W H a b) : cover B ⊆ (board W H).cells := by
  intro z h
  obtain ⟨i,_,h⟩ := mem_biUnion.mp h
  exact mem_product.mpr ⟨g.xL i (mem_product.mp h).1, g.yL i (mem_product.mp h).2⟩

theorem Good.waste (g : Good B W H a b) (area : W*H=n*(a*b)+K) :
    (missing B W H).card = K := by
  have ec : (cover B).card = n*(a*b) := by
    unfold cover
    rw [card_biUnion (by intro i _ j _ h; exact g.sep i j h)]
    have ac (i : Fin n) : (B i).cells.card = a*b := by
      rw [Box.size]
      rcases g.dir i with ⟨h,k⟩|⟨h,k⟩ <;> simp [h,k,Nat.mul_comm]
    rw [sum_congr rfl (fun i _ => ac i)]
    simp
  have h := sum_sdiff g.sub (f := fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,ec,Box.size,board] at h
  change (missing B W H).card + n*(a*b) = W*H at h
  omega

def Misses (f : ℕ × ℕ → ℕ) (S : Finset (ℕ × ℕ)) (m r : ℕ) : Prop :=
  ∀ z ∈ S, f z % m ≠ r

theorem avoid (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (h : S.card < m) :
    ∃ r < m, Misses f S m r := by
  have hlt : (S.image (fun z => f z%m)).card < (range m).card := by
    rw [card_range]
    exact lt_of_le_of_lt card_image_le h
  obtain ⟨r,hr,hm⟩ : ∃ r ∈ range m, r ∉ S.image (fun z => f z%m) := by
    by_contra h
    have hs : range m ⊆ S.image (fun z => f z%m) := by
      intro r hr
      by_contra he
      exact h ⟨r,hr,he⟩
    exact not_lt.mpr (card_le_card hs) hlt
  exact ⟨r,mem_range.mp hr, fun z hz e => hm (mem_image.mpr ⟨z,hz,e⟩)⟩

theorem Good.product (g : Good B W H a b) (hm : m=a ∨ m=b) {r s : ℕ}
    (hr : r<m) (hs : s<m) (hx : Misses Prod.fst (missing B W H) m r)
    (hy : Misses Prod.snd (missing B W H) m s) :
    ((W : ℤ) - m*(res m r (axis 0 W)).card) * ((H : ℤ) - m*(res m s (axis 0 H)).card)
      = (missing B W H).card := by
  have hc : ∑ z ∈ cover B, charge m r s z = 0 := by
    unfold cover
    rw [sum_biUnion (by intro i _ j _ h; exact g.sep i j h)]
    exact sum_eq_zero fun i _ => zero_charge m r s hr hs (B i) (by
      have := g.dir i
      omega)
  have hv : ∑ z ∈ missing B W H, charge m r s z = (missing B W H).card := by
    calc
      _ = ∑ _z ∈ missing B W H, (1 : ℤ) := sum_congr rfl fun z hz => by
        simp [charge,mark,hx z hz,hy z hz]
      _ = _ := by simp
  have h := sum_sdiff g.sub (f := charge m r s)
  change (∑ z ∈ missing B W H, charge m r s z) + _ = _ at h
  rw [hc,hv,add_zero,box_charge] at h
  exact h.symm

end PalletLoading.Lines
