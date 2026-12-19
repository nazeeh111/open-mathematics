import FrameRegions
import GridStretch

/-! A signed change of coordinates. Global monotonicity is unnecessary.
The hypotheses test the two lengths on each tile and on missing cells. -/

namespace PalletLoading.Signed
open Finset Lines Grids

variable {n W H a b L M c : ℕ} {Z : Fin n → Box} {f g : ℕ → ℤ}

def jump (f : ℕ → ℤ) (x : ℕ) := f (x+1)-f x

def test (f g : ℕ → ℤ) (z : ℕ × ℕ) := jump f z.1 * jump g z.2

def change (f : ℕ → ℤ) (x w : ℕ) := f (x+w)-f x

theorem telescope (f : ℕ → ℤ) (x w : ℕ) :
    ∑ u ∈ axis x w, jump f u = change f x w := by
  unfold axis
  rw [sum_image (by intro i _ j _ e; exact Nat.add_left_cancel e)]
  induction w with
  | zero => simp [change]
  | succ w ih =>
    rw [sum_range_succ,ih]
    simp only [jump,change,Nat.add_succ,Nat.add_zero]
    omega

theorem telescope_box (f g : ℕ → ℤ) (p : Box) :
    (∑ z ∈ p.cells, test f g z) = change f p.x p.w * change g p.y p.h := by
  simp only [Box.cells,Box.xs,Box.ys,test,sum_product,← mul_sum,← sum_mul,telescope]

theorem balance (ok : Good Z W H a b) (f g : ℕ → ℤ) :
    ∑ z ∈ missing Z W H, test f g z +
    ∑ i, change f (Z i).x (Z i).w * change g (Z i).y (Z i).h =
    change f 0 W * change g 0 H := by
  have e := sum_sdiff ok.sub (f:=test f g)
  rw [cover,sum_biUnion (by intro i _ j _ h; exact ok.sep i j h)] at e
  simp only [telescope_box,board] at e
  exact e

def step (f : ℕ → ℤ) (i : ℤ) (x : ℕ) : ℤ := if i < f x then 1 else 0

theorem cross (x w : ℕ) (i : ℤ) (h : 0 ≤ change f x w) :
    change (step f i) x w = if f x ≤ i ∧ i < f (x+w) then 1 else 0 := by
  unfold change at *
  unfold step
  split_ifs <;> omega

def inside (f g : ℕ → ℤ) (p : Box) (i j : ℤ) : Prop :=
  f p.x ≤ i ∧ i < f (p.x+p.w) ∧ g p.y ≤ j ∧ j < g (p.y+p.h)

def directed (f g : ℕ → ℤ) (p : Box) : Prop :=
  0 ≤ change f p.x p.w ∧ 0 ≤ change g p.y p.h

theorem at_point (p : Box) (ok : directed f g p) (i j : ℤ) :
    0 ≤ change (step f i) p.x p.w * change (step g j) p.y p.h := by
  rw [cross _ _ _ ok.1,cross _ _ _ ok.2]
  split_ifs <;> decide

theorem present {p : Box} {i j : ℤ} (h : inside f g p i j) :
    change (step f i) p.x p.w * change (step g j) p.y p.h = 1 := by
  obtain ⟨x,y,z,u⟩ := h
  simp only [change,step,if_pos y,if_pos u,if_neg (not_lt_of_ge x),if_neg (not_lt_of_ge z)]
  decide

def value (f g : ℕ → ℤ) (i j : ℤ) (p : Box) :=
  change (step f i) p.x p.w * change (step g j) p.y p.h

theorem usage (ok : Good Z W H a b)
    (clean : ∀ z ∈ missing Z W H, 0 ≤ jump f z.1 ∧ 0 ≤ jump g z.2) (i j : ℤ) :
    ∑ k, value f g i j (Z k) ≤ value f g i j (board W H) := by
  have h := balance ok (step f i) (step g j)
  have nn : 0 ≤ ∑ z ∈ missing Z W H, test (step f i) (step g j) z := by
    refine sum_nonneg fun z hz => ?_
    exact at_point ⟨z.1,z.2,1,1⟩ (clean z hz) i j
  simp only [value,board,add_zero,zero_add]
  unfold change at h
  simp only [zero_add] at h
  unfold change
  simp only [zero_add]
  omega

theorem walls (ok : Good Z W H a b) (fw : f 0 ≤ f W)
    (clean : ∀ z ∈ missing Z W H, 0 ≤ jump f z.1 ∧ 0 ≤ jump g z.2)
    (dir : ∀ k, directed f g (Z k)) {k : Fin n} {i j : ℤ}
    (h : inside f g (Z k) i j) : inside f g (board W H) i j := by
  have u := usage ok clean i j
  have l := single_le_sum (f:=fun k => value f g i j (Z k))
    (fun t _ => at_point _ (dir t) _ _) (mem_univ k)
  have lo : 1 ≤ value f g i j (board W H) := by
    rw [← present h]
    exact l.trans u
  simp only [value,board,change,step,zero_add] at lo
  simp only [inside,board,zero_add]
  split_ifs at lo <;> omega

theorem unique (ok : Good Z W H a b)
    (clean : ∀ z ∈ missing Z W H, 0 ≤ jump f z.1 ∧ 0 ≤ jump g z.2)
    (dir : ∀ k, directed f g (Z k)) {k t : Fin n} (ne : k ≠ t) {i j : ℤ}
    (h : inside f g (Z k) i j) (e : inside f g (Z t) i j) : False := by
  have u := usage ok clean i j
  have l := sum_le_sum_of_subset_of_nonneg (f:=fun k => value f g i j (Z k))
    (show ({k,t} : Finset (Fin n)) ⊆ univ from subset_univ _)
    (fun z _ _ => at_point _ (dir z) _ _)
  rw [sum_pair ne] at l
  have low : 2 ≤ value f g i j (board W H) := by
    have l' := l.trans u
    unfold value at l' ⊢
    rw [present h,present e] at l'
    exact l'
  simp only [value,board,change,step,zero_add] at low
  split_ifs at low <;> omega

#print axioms walls
#print axioms unique
end PalletLoading.Signed
