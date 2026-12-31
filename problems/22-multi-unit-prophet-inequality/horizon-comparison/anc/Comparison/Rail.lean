import Comparison.Delay
import Comparison.Products

/-! Linear inequalities on differences of spline profiles. The two
extensions have the same slope, so one checks only the stored knots.
A derivative need not itself be convex. -/
namespace Prophet58.Support.Delay
open Set Channel Channel.Form

def column (b : Band) (v : ℕ) := b.col v b.offset

structure Rate where
  up : ℕ
  down : ℕ

def boost : ℕ := 32
def Rate.row (r : Rate) (b : Band) := times boost (column b r.up-column b r.down)
def Rate.good (r : Rate) (b : Band) :=
  b.shape r.up && b.shape r.down && le b.len (column b r.down) (column b r.up)

noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 4700
def H (b : Band) (a : ℕ) := heightAt (b.profile a)
def Rate.value (r : Rate) (b : Band) (x : ℝ) :=
  (boost:ℝ)*(H b r.up x-H b r.down x)

def Shows (b : Band) (v : Form) (f : ℝ → ℝ) : Prop :=
  ∃ y : ℕ → ℝ, Realizes b.len v y ∧ ∀ x, heightAt (fun i => y (b.core i)) x = f x

variable {b : Band} {v w : Form} {f g : ℝ → ℝ} {r : Rate}

theorem Shows.combine (a : Shows b v f) (c : Shows b w g) :
    Shows b (v+w) (fun x => f x+g x) := by
  obtain ⟨y,p,e⟩ := a
  obtain ⟨z,q,t⟩ := c
  refine ⟨_,p.add q,fun x => ?_⟩
  dsimp only
  rw [← e,← t]
  unfold heightAt piece quad
  ring

theorem Shows.scale (a : Shows b v f) (k : ℕ) :
    Shows b (times k v) (fun x => (k:ℝ)*f x) := by
  obtain ⟨y,p,e⟩ := a
  refine ⟨_,p.scale k,fun x => ?_⟩
  dsimp only
  rw [← e]
  unfold heightAt piece quad
  ring

theorem Shows.compare (a : Shows b v f) (c : Shows b w g)
    (p : le b.len v w = true) (x : ℝ) : f x ≤ g x := by
  obtain ⟨y,h,e⟩ := a
  obtain ⟨z,q,t⟩ := c
  have d (i : ℤ) : y (b.core i) ≤ z (b.core i) :=
    h.compare q p ((min_le_right _ _).trans_lt b.len_last)
  rw [← e,← t]
  obtain ⟨i,s,u,rfl⟩ := located x
  rw [(on_cell _ i u).1,(on_cell (fun i => z (b.core i)) i u).1]
  exact quad_mono u (div_le_div_of_nonneg_right (add_le_add (d _) (d _)) (by norm_num))
    (d _) (div_le_div_of_nonneg_right (add_le_add (d _) (d _)) (by norm_num))

theorem difference_ok (a c : ℕ) :
    Shows b (column b a - column b c) (fun x => H b a x - H b c x) := by
  refine ⟨_,(row_ok b.len a b.offset).sub (row_ok b.len c b.offset),fun x => ?_⟩
  simp only [H,heightAt,piece,quad,Band.profile,Band.valAt]
  ring

theorem rate_ok (r : Rate) (b : Band) : Shows b (r.row b) (r.value b) :=
  (difference_ok r.up r.down).scale boost

theorem zero_ok (b : Band) : Shows b (lit b.len 0) (fun _ => 0) := by
  refine ⟨_,lit_ok b.len 0,fun x => ?_⟩
  simp [heightAt,piece,quad]

theorem Rate.positive (a : r.good b = true) (x : ℝ) : 0 ≤ r.value b x := by
  simp only [Rate.good,Bool.and_eq_true] at a
  let y := b.profile r.up
  let z := b.profile r.down
  have v (i : ℤ) : z i ≤ y i := by
    have l : b.core i < b.len := (min_le_right _ _).trans_lt b.len_last
    have t := (row_ok b.len r.down b.offset).compare (row_ok b.len r.up b.offset) a.2 l
    exact add_le_add t le_rfl
  unfold Rate.value
  refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
  obtain ⟨i,s,u,rfl⟩ := located x
  change heightAt z _ ≤ heightAt y _
  rw [(on_cell z i u).1,(on_cell y i u).1]
  exact quad_mono u (div_le_div_of_nonneg_right (add_le_add (v _) (v _)) (by norm_num))
    (v _) (div_le_div_of_nonneg_right (add_le_add (v _) (v _)) (by norm_num))

end
end Prophet58.Support.Delay
