import Comparison.Level
import Comparison.SumPrice

/-! Mixed inequalities can have several translates of several profiles.
Combine the integer bounds linearly, leaving the nonnegative price
parameter free until the last step. -/
namespace Prophet58.Support
open Set Channel Curve Curve.Level

structure Products where
  first : Ordinates
  second : Ordinates

namespace Products
def plus (a b : Products) : Products := ⟨a.first.add b.first,a.second.add b.second⟩
def scale (m : ℕ) (a : Products) : Products :=
  ⟨Ordinates.multiply m a.first,Ordinates.multiply m a.second⟩

def block (K M a v : ℕ) (s : TestBlock) : Products :=
  ⟨Ordinates.multiply M (Ordinates.term s.n a v s.c s.right),
    Ordinates.multiply K (Ordinates.term s.n v v s.c s.left)⟩

def check (n m : ℕ) (b : Band) (w : Tariffs) (x : Products) : Bool :=
  Ordinates.check n (m*TestBlock.den b) x.first x.second w

def area (b : Band) (s : TestBlock) : Bool :=
  decide (2 ≤ s.c ∧ s.c+(s.n+1)+1 ≤ b.len+b.offset) &&
  s.right.ok b (s.n+1) && s.left.ok b (s.n+1)

noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 5300

def Models (n : ℕ) (p : Products) (F : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∃ A B : ℕ → ℝ → ℝ, Ordinates.Bounds n p.first A ∧ Ordinates.Bounds n p.second B ∧
    ∀ i t l, A i t + l*B i t = F i t l

variable {n m i K M a v : ℕ} {t l : ℝ} {p r : Products}
  {F G : ℕ → ℝ → ℝ → ℝ} {b : Band} {w : Tariffs} {s : TestBlock}

theorem Models.rewrite (h : Models n p F) (eq : ∀ i t l, F i t l = G i t l) :
    Models n p G := by
  obtain ⟨A,B,a,c,y⟩ := h
  exact ⟨A,B,a,c,fun i t l => (y i t l).trans (eq i t l)⟩

theorem Models.add (x : Models n p F) (y : Models n r G) :
    Models n (plus p r) (fun i t l => F i t l + G i t l) := by
  obtain ⟨A,B,a,c,h⟩ := x
  obtain ⟨C,D,d,e,g⟩ := y
  refine ⟨_,_,a.combine d,c.combine e,fun i t l => ?_⟩
  change A i t + C i t + l*(B i t+D i t) = F i t l + G i t l
  rw [← h,← g]
  ring

theorem Models.mul (x : Models n p F) (m : ℕ) :
    Models n (scale m p) (fun i t l => (m:ℝ) * F i t l) := by
  obtain ⟨A,B,a,c,h⟩ := x
  refine ⟨_,_,a.scale m,c.scale m,fun i t l => ?_⟩
  change (m:ℝ)*A i t + l*(m*B i t) = m*F i t l
  rw [← h]
  ring

theorem Models.bound (x : Models n p F) (hw : w.valid = true)
    (hr : 0 < b.R) (hm : 0 < m) (h : check n m b w p = true)
    (hi : i < n) (ht : t ∈ Icc (0:ℝ) 1) (hl : 0 ≤ l) :
    F i t l ≤ m*w.amount b*l^(w.deg+1) := by
  obtain ⟨A,B,a,c,z⟩ := x
  rw [← z]
  exact Ordinates.sound a c hw hr hm h hi ht hl

def level (b : Band) (v : ℕ) : Level :=
  ⟨heightAt (b.profile v),slopeAt (b.profile v)⟩

def move (K M : ℕ) (b : Band) (s : TestBlock) (a v : Level) (i : ℕ) (t l : ℝ) :=
  let q := Ordinates.position b s.c i t
  Curve.excess (pair K M 0 q a v) q (-s.right.val s.c) (s.left.val s.c) l

theorem block_ok (K M : ℕ) (h : area b s = true)
    (u : b.shape a = true) (d : b.shape v = true) :
    Models s.n (block K M a v s) (move K M b s (level b a) (level b v)) := by
  simp only [area,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨c,o⟩,r⟩,f⟩ := h
  have x := Ordinates.term_ok u d c o r
  have y := Ordinates.term_ok d d c o f
  refine ⟨_,_,x.scale M,y.scale K,fun i t l => ?_⟩
  simp only [move,level,pair,Curve.excess,data,Ordinates.above]
  ring

end
end Products
end Prophet58.Support

