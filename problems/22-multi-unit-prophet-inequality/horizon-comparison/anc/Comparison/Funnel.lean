import Comparison.Arc
import Comparison.Path

/-! A table whose two endpoints have separate prices and shifts. -/
namespace Prophet58.Support
open Channel Set
structure Patch where
  row : ℕ
  tiles : List Duo

namespace Funnel

def layout (a : Angle) : Region := ⟨a.band,a.B,a.L,1⟩

def run (a : Angle) (H : ℕ) : ℕ → ℕ → List Patch → Bool
  | b,_,[] => decide (a.L+1 ≤ b)
  | b,u,s::ss =>
    a.band.shape s.row && Path.cheap (layout a) H (b+1) s.row &&
    Arc.ok a b u s.row s.tiles && run a H (b+1) s.row ss

def checked (a : Angle) (H u : ℕ) (ss : List Patch) : Bool :=
  a.valid && a.band.shape u && run a H 0 u ss

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {a : Angle} {H b u v k m : ℕ} {ss : List Patch} {t : ℝ}

structure Rows (a : Angle) (H l u : ℕ) (d : ℕ → ℕ) : Prop where
  first : d l = u
  shape : ∀ i, a.band.shape (d i) = true
  cost : ∀ i, l < i → i ≤ a.L+1 → Path.cheap (layout a) H i (d i) = true
  step : ∀ i, l ≤ i → i < a.L+1 → ∃ tiles, Arc.ok a i (d i) (d (i+1)) tiles = true

theorem rows (h : a.band.shape u = true) (v : run a H b u ss = true) :
    ∃ d, Rows a H b u d := by
  induction ss generalizing b u with
  | nil =>
    simp only [run,decide_eq_true_eq] at v
    exact ⟨fun _ => u,rfl,fun _ => h,fun i ih ib => by omega,fun i ih ib => by omega⟩
  | cons s ss ih =>
    simp only [run,Bool.and_eq_true] at v
    obtain ⟨⟨⟨e,c⟩,r⟩,z⟩ := v
    obtain ⟨d,g⟩ := ih e z
    refine ⟨fun i => if i=b then u else d i,by simp,?_,?_,?_⟩
    · intro i
      dsimp only
      split
      · exact h
      exact g.shape i
    · intro i ib il
      rw [if_neg (by omega : i ≠ b)]
      rcases (show b+1 ≤ i by omega).eq_or_lt with f|f
      · rw [← f,g.first]
        exact c
      exact g.cost i f il
    intro i ib il
    rw [if_neg (by omega : i+1 ≠ b)]
    rcases ib.eq_or_lt with f|f
    · subst i
      rw [if_pos rfl,g.first]
      exact ⟨s.tiles,r⟩
    rw [if_neg f.ne']
    exact g.step i f il

theorem transport {z x K M μ : ℝ} {j : ℕ} (h : Test K M μ j
    (heightAt (a.band.profile u)) (heightAt (a.band.profile v)) (a.center+x/U) z) :
    Test K M μ j (Path.moved (layout a) u) (Path.moved (layout a) v) x (z*U) := by
  obtain ⟨A,D,l,f⟩ := h
  have up := U_pos
  refine ⟨A,D/U,fun y => ?_,fun w g => ?_⟩
  · change _ ≤ heightAt (a.band.profile v) (a.center+y/U)
    convert l (a.center+y/U) using 1
    ring
  change M*(heightAt (a.band.profile u) (a.center+x/U) - A) +
    w*K*(heightAt (a.band.profile v) (a.center+(x-z*U)/U) - (A-z*U*(D/U))) ≤ _
  rw [show (x-z*U)/U=x/U-z by rw [sub_div,mul_div_cancel_right₀ _ up.ne'],← add_sub_assoc,
    show z*U*(D/U)=z*D by field_simp;ring]
  exact f w g

theorem amount_nn (e : Angle.Chosen a (k+1:ℕ) t) : 0 ≤ a.amount t := by
  have l := e.lo
  have y := sub_nonneg.mpr e.hi
  unfold Angle.amount blend Tariffs.amount Band.scaleX weight
  positivity

def stretch (a : Angle) (k : ℕ) (t : ℝ) := a.stride k t * U

theorem bound (c : checked a H u ss = true) (f : Angle.Chosen a (k+1:ℕ) t)
    (ml : a.B ≤ m+2) (mu : m+2 ≤ a.L+1) :
    ∃ W, Bound k m a.low.deg (stretch a (k+1) t) (a.amount t) W ∧
      W (m+2) 0 ≤ a.band.scaleX * ((H:ℝ)/S) := by
  simp only [checked,Bool.and_eq_true] at c
  obtain ⟨d,g⟩ := rows c.1.2 c.2
  have up := U_pos
  refine ⟨fun i => Path.moved (layout a) (d i),⟨mul_pos f.bounds.1 up,
    amount_nn f,fun i x => Band.pos_height (g.shape i) _,?_,
    fun i => Path.moved_shape (r:=layout a) (g.shape i),?_⟩,?_⟩
  · intro x
    have l := Band.linear_height (g.shape 0) (a.center+x/U)
    rw [show a.center+x/U-a.band.J-1/2=x/U by unfold Angle.center; ring,
      div_mul_cancel₀ _ up.ne'] at l
    exact l
  · intro b hb w wl wh
    obtain ⟨tiles,h⟩ := g.step b (Nat.zero_le b) (hb.trans_le mu)
    let x := Support.pos (stretch a (k+1) t) b (feedback m w)
    have e : a.center + x/U = a.center + a.stride (k+1:ℕ) t*(feedback m w-b) := by
      unfold x Support.pos stretch
      rw [mul_right_comm (a.stride _ _),mul_div_cancel_right₀ _ up.ne']
    obtain ⟨y,l,v⟩ := Arc.step h f (g.shape b) (g.shape (b+1)) ml mu wl wh e
    rw [Nat.cast_succ] at v
    refine ⟨y*U,?_,transport v⟩
    unfold stretch
    rw [mul_right_comm (a.stride _ _)]
    exact mul_le_mul_of_nonneg_right l up.le
  have y := g.cost (m+2) (by omega) mu
  simp only [Path.cheap,decide_eq_true_eq] at y
  have j := (Nat.cast_le (α:=ℝ)).mpr (y.resolve_left (not_lt.mpr ml))
  simp only [Nat.cast_mul,Nat.cast_ofNat] at j
  dsimp only [Path.moved,Band.scaleX]
  rw [zero_div,add_zero,Path.center_value (r:=layout a) f.data.radius,← mul_div_assoc,
    le_div_iff₀ S_pos]
  change (Path.initialValue (layout a) (d (m+2)):ℝ) * S ≤ 8*a.band.R*U*H at j
  change _ ≤ (a.band.R:ℝ)*U*H
  linarith only [j]

end
end Funnel
end Prophet58.Support

