import Comparison.Row
import Comparison.Bound

/-!
A certificate contains a starting row and one new row for each increase
of the pass budget.  Any row in the requested range can serve as the
root.  The supporting lines need not be the same on different rows.
-/
namespace Prophet58.Support
open Channel Channel.Form Set

structure Slice where
  row : ℕ
  tiles : List Tile

namespace Path

def initialValue (r : Region) (x : ℕ) :=
  let i := r.band.J+r.band.offset
  entry x (i-1) + 6 * entry x i + entry x (i+1)

def cheap (r : Region) (H b x : ℕ) : Bool :=
  decide (b < r.B ∨ initialValue r x * S ≤ 8*r.band.R*U*H)

def run (r : Region) (p : Tariffs) (H : ℕ) : ℕ → ℕ → List Slice → Bool
  | b,_,[] => decide (r.L+1 ≤ b)
  | b,u,s::ss =>
    r.band.shape s.row && cheap r H (b+1) s.row &&
    Row.ok r p b u s.row s.tiles && run r p H (b+1) s.row ss

def valid (r : Region) (p : Tariffs) (H u : ℕ) (ss : List Slice) : Bool :=
  r.ready && p.valid && r.band.shape u && run r p H 0 u ss

noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 3600
variable {r : Region} {p : Tariffs} {H b u v k m : ℕ} {ss : List Slice}

/-- The certificate is also useful in pieces. Concatenation shares
the exact last row, so no error is incurred at the join. -/
structure Rows (r : Region) (p : Tariffs) (H l u : ℕ) (d : ℕ → ℕ) : Prop where
  first : d l = u
  shape : ∀ i, r.band.shape (d i) = true
  cost : ∀ i, l < i → i ≤ r.L+1 → cheap r H i (d i) = true
  step : ∀ i, l ≤ i → i < r.L+1 → ∃ tiles, Row.ok r p i (d i) (d (i+1)) tiles = true

theorem rows (h : r.band.shape u = true) (v : run r p H b u ss = true) :
    ∃ d, Rows r p H b u d := by
  induction ss generalizing b u with
  | nil =>
    simp only [run,decide_eq_true_eq] at v
    exact ⟨fun _ => u,rfl,fun _ => h,fun i ih ib => by omega,fun i ih ib => by omega⟩
  | cons s ss ih =>
    simp only [run,Bool.and_eq_true] at v
    obtain ⟨⟨⟨a,c⟩,t⟩,z⟩ := v
    obtain ⟨d,g⟩ := ih a z
    refine ⟨fun i => if i=b then u else d i,by simp,?_,?_,?_⟩
    · intro i
      dsimp only
      split
      · exact h
      exact g.shape i
    · intro i ib il
      rw [if_neg (by omega : i ≠ b)]
      rcases (show b+1 ≤ i by omega).eq_or_lt with e|e
      · rw [← e,g.first]
        exact c
      exact g.cost i e il
    intro i ib il
    rw [if_neg (by omega : i+1 ≠ b)]
    rcases ib.eq_or_lt with e|e
    · subst i
      rw [if_pos rfl,g.first]
      exact ⟨s.tiles,t⟩
    rw [if_neg e.ne']
    exact g.step i e il

theorem center_value (h : 1 ≤ r.band.J) (x : ℕ) :
    heightAt (r.band.profile x) r.center = (initialValue r x:ℝ)/8 := by
  let b := r.band
  have ht : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have y := (on_cell (b.profile x) (b.J:ℤ) ht).1
  rw [Int.cast_natCast] at y
  unfold Region.center initialValue
  dsimp only
  change heightAt (b.profile x) (b.J+1/2:ℝ) =
    ((entry x (b.J+b.offset-1)+6*entry x (b.J+b.offset)+entry x (b.J+b.offset+1):ℕ):ℝ)/8
  change 1 ≤ b.J at h
  rw [y,piece,show (b.J:ℤ)-1=↑(b.J-1:ℕ) by omega,
      show (b.J:ℤ)+1=↑(b.J+1:ℕ) by omega,
      b.inner x (show b.J-1 ≤ 2*b.J by omega),
      b.inner x (show b.J ≤ 2*b.J by omega),
      b.inner x (show b.J+1 ≤ 2*b.J by omega),
      show b.J-1+b.offset=b.J+b.offset-1 by omega,
      show b.J+1+b.offset=b.J+b.offset+1 by omega]
  simp only [quad,Band.valAt,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

def moved (r : Region) (v : ℕ) (x : ℝ) : ℝ :=
  heightAt (r.band.profile v) (r.center + x/U)

def stretch (r : Region) (k : ℕ) := r.stride k * U

theorem moved_shape (hv : r.band.shape v = true) : Supported (moved r v) := by
  intro x
  obtain ⟨D,g⟩ := spline (Band.convex hv) (r.center+x/U)
  refine ⟨D/U,fun y => ?_⟩
  unfold moved
  have d := g (r.center+y/U)
  convert d using 1
  ring

theorem transport {z x K M : ℝ} (h : Test K M (p.amount r.band) p.deg
    (heightAt (r.band.profile u)) (heightAt (r.band.profile v)) (r.center+x/U) z) :
    Test K M (p.amount r.band) p.deg (moved r u) (moved r v) x (z*U) := by
  obtain ⟨A,D,l,t⟩ := h
  have up := U_pos
  refine ⟨A,D/U,fun y => ?_,fun a g => ?_⟩
  · unfold moved
    convert l (r.center+y/U) using 1
    ring
  unfold moved
  rw [show (x-z*U)/U=x/U-z by rw [sub_div,mul_div_cancel_right₀ _ up.ne'],← add_sub_assoc,
    show z*U*(D/U)=z*D by field_simp; ring]
  exact t a g

theorem bound (h : valid r p H u ss = true)
    (kl : r.band.low ≤ k+1) (ku : k+1 ≤ r.band.high)
    (ml : r.B ≤ m+2) (mu : m+2 ≤ r.L+1) :
    ∃ W, Bound k m p.deg (stretch r (k+1)) (p.amount r.band) W ∧
      W (m+2) 0 ≤ r.band.scaleX * ((H:ℝ)/S) := by
  simp only [valid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨reg,pt⟩,a⟩,z⟩ := h
  obtain ⟨_,_,_,_,_,R,J⟩ := Region.specifications reg
  obtain ⟨d,g⟩ := rows a z
  have up := U_pos
  refine ⟨fun i => moved r (d i),⟨mul_pos (r.stride_pos reg (Nat.succ_pos k)) up,
    mul_nonneg (Band.scale_pos R).le (weight_nn _),fun i x => Band.pos_height (g.shape i) _,
    ?_,fun i => moved_shape (g.shape i),?_⟩,?_⟩
  · intro x
    have l := Band.linear_height (g.shape 0) (r.center+x/U)
    rw [show r.center+x/U-r.band.J-1/2=x/U by unfold Region.center; ring,
      div_mul_cancel₀ _ up.ne'] at l
    exact l
  · intro b hb w wl wh
    obtain ⟨tiles,f⟩ := g.step b (Nat.zero_le b) (hb.trans_le mu)
    let x := Support.pos (stretch r (k+1)) b (feedback m w)
    have e : r.center + x/U = r.center + r.stride (k+1:ℕ)*(feedback m w-b) := by
      unfold x Support.pos stretch
      rw [mul_right_comm (r.stride _),mul_div_cancel_right₀ _ up.ne']
    obtain ⟨y,l,v⟩ := Row.step (g.shape b) (g.shape (b+1)) pt reg f kl ku ml mu wl wh e
    rw [Nat.cast_succ] at v
    refine ⟨y*U,?_,transport v⟩
    unfold stretch
    rw [mul_right_comm (r.stride _)]
    exact mul_le_mul_of_nonneg_right l up.le
  have c := g.cost (m+2) (by omega) mu
  simp only [cheap,decide_eq_true_eq] at c
  have y := (Nat.cast_le (α:=ℝ)).mpr (c.resolve_left (not_lt.mpr ml))
  simp only [Nat.cast_mul,Nat.cast_ofNat] at y
  dsimp only [moved,Band.scaleX]
  rw [zero_div,add_zero,center_value J,← mul_div_assoc,le_div_iff₀ S_pos]
  linarith only [y]

end
end Path
end Prophet58.Support

