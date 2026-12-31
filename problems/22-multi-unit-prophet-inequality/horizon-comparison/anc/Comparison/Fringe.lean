import Comparison.Lane

/-! The constant and linear extensions require no subdivision. For
all intermediate times the two extreme heights simply have to increase.
-/
namespace Prophet58.Support
open Set Channel Curve Curve.Level Products

namespace Span
def sides (z : Span) (b : Band) : Bool :=
  let u := b.offset
  let v := 2*b.J+b.offset
  decide (entry z.a u ≤ entry z.b u ∧ entry z.b u ≤ entry z.c u ∧
    entry z.a v ≤ entry z.b v ∧ entry z.b v ≤ entry z.c v)

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {z : Span} {a : Angle} {b : Band} {k i : ℕ} {p q r t x y d : ℝ}

def atTime (z : Span) (b : Band) (t : ℝ) := path t (z.A b) (z.B b) (z.C b)
def value (z : Span) (b : Band) (i : ℕ) := z.atTime b (i*z.step)

theorem step_mem (z : Span) : z.step ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold step; positivity,by
    unfold step
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))⟩

theorem step_one (z : Span) : ((z.r:ℝ)+1)*z.step=1 := by
  unfold step
  field_simp

theorem clock (h : i ≤ z.r) :
    ∃ t ∈ Icc (0:ℝ) 1, (i:ℝ)=z.r*t ∧ i*z.step=(1-z.step)*t ∧
      (i+1:ℝ)*z.step=z.step+(1-z.step)*t := by
  obtain ⟨t,l,u,e⟩ := fraction (Nat.cast_nonneg (α:=ℝ) i) (Nat.cast_le.mpr h)
  have c : (i:ℝ)=z.r*t := by linarith only [e]
  have g : ((z.r:ℝ)+1)*z.step*t = 1*t := congrArg (fun v : ℝ => v*t) (step_one z)
  refine ⟨t,⟨l,u⟩,c,?_,?_⟩ <;> rw [c] <;> linarith only [g]

theorem mem_time (h : i ≤ z.r+1) : (i:ℝ)*z.step ∈ Icc (0:ℝ) 1 := by
  have e : (i:ℝ) ≤ z.r+1 := by exact_mod_cast h
  exact ⟨mul_nonneg (Nat.cast_nonneg i) z.step_mem.1,
    (mul_le_mul_of_nonneg_right e z.step_mem.1).trans_eq z.step_one⟩

theorem initial (z : Span) (b : Band) : z.value b 0 = z.A b := by
  simp only [value,atTime,Nat.cast_zero,zero_mul,Level.zero]

theorem final_value (z : Span) (b : Band) : z.value b (z.r+1) = z.C b := by
  rw [value,atTime,Nat.cast_add,Nat.cast_one,z.step_one,Level.one]

theorem direction (h : z.shapes b = true) (ht : t ∈ Icc (0:ℝ) 1) :
    (z.atTime b t).Good := by
  simp only [shapes,Bool.and_eq_true] at h
  exact (Track.direction h.1.1).path (Track.direction h.1.2) (Track.direction h.2) ht

theorem nonnegative (h : z.shapes b = true) (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) :
    0 ≤ (z.atTime b t).height x := by
  simp only [shapes,Bool.and_eq_true] at h
  have l := ht.1
  have u := sub_nonneg.mpr ht.2
  have a₀ := Band.pos_height h.1.1 x
  have a₁ := Band.pos_height h.1.2 x
  have a₂ := Band.pos_height h.2 x
  simp only [atTime,A,B,C,Products.level,path,Level.affine,avg]
  positivity

theorem avg_time (h : p ≤ q) (e : x ≤ y) : avg x p q ≤ avg y p q := by
  unfold avg
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e)]

theorem ordered (h : z.sides a.band = true) (out : x ≤ 0 ∨ (a.finish:ℝ) ≤ x)
    (ty : t ∈ Icc (0:ℝ) 1) (tr : r ∈ Icc (0:ℝ) 1) (g : t ≤ r) :
    (z.atTime a.band t).height x ≤ (z.atTime a.band r).height x := by
  simp only [sides,decide_eq_true_eq] at h
  obtain ⟨u,v,w,s⟩ := h
  have e : (z.A a.band).height x ≤ (z.B a.band).height x ∧
      (z.B a.band).height x ≤ (z.C a.band).height x := by
    simp only [A,B,C,Products.level]
    rcases out with f|f
    · rw [(a.band.low_tail z.a f).1,(a.band.low_tail z.b f).1,(a.band.low_tail z.c f).1]
      exact ⟨Nat.cast_le.mpr u,Nat.cast_le.mpr v⟩
    have l : ((2*a.band.J:ℕ):ℝ)+1 ≤ x := by
      simp only [Angle.finish,Nat.cast_add,Nat.cast_one] at f
      linarith only [f,Nat.cast_nonneg (α:=ℝ) a.tail]
    rw [(a.band.high_tail z.a l).1,(a.band.high_tail z.b l).1,(a.band.high_tail z.c l).1]
    have h₁ : Band.valAt z.a (2*a.band.J+a.band.offset) ≤
        Band.valAt z.b (2*a.band.J+a.band.offset) := Nat.cast_le.mpr w
    have h₂ : Band.valAt z.b (2*a.band.J+a.band.offset) ≤
        Band.valAt z.c (2*a.band.J+a.band.offset) := Nat.cast_le.mpr s
    constructor <;> linarith only [h₁,h₂]
  exact (avg_time (avg_le ty.1 ty.2 e.1 e.2) g).trans
    (avg_le tr.1 tr.2 (avg_time e.1 g) (avg_time e.2 g))

theorem tail_line (a : Angle) (k : ℕ) (hp : 0 ≤ d) (hd : d ≤ a.tail)
    (out : x ≤ 0 ∨ (a.finish:ℝ) ≤ x) :
    (Products.level a.band k).height (x-d) =
    (Products.level a.band k).height x-d*(Products.level a.band k).slope x := by
  simp only [Products.level]
  rcases out with e|e
  · rw [(a.band.low_tail k e).1,(a.band.low_tail k e).2,
      (a.band.low_tail k (show x-d ≤ 0 by linarith only [hp,e])).1,mul_zero,sub_zero]
  have j : ((2*a.band.J:ℕ):ℝ)+1 ≤ x-d := by
    simp only [Angle.finish,Nat.cast_add,Nat.cast_one] at e
    linarith only [e,hd]
  have l : ((2*a.band.J:ℕ):ℝ)+1 ≤ x := by linarith only [hp,j]
  rw [(a.band.high_tail k j).1,(a.band.high_tail k l).1,(a.band.high_tail k l).2]
  ring

theorem tail (h : z.shapes a.band = true) (s : z.sides a.band = true)
    (out : x ≤ 0 ∨ (a.finish:ℝ) ≤ x) (hp : 0 ≤ d) (hd : d ≤ a.tail)
    (hi : i ≤ z.r) :
    Test z.K z.M (a.low.amount a.band) a.low.deg
      (z.value a.band i).height (z.value a.band (i+1)).height x d := by
  have tl := mem_time (show i ≤ z.r+1 by omega)
  have th := mem_time (show i+1 ≤ z.r+1 by omega)
  have o := ordered s out tl th
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) z.step_mem.1)
  let L := z.value a.band (i+1)
  have e : L.height (x-d)=L.height x-d*L.slope x := by
    simp only [L,value,atTime,path,Level.affine,A,B,C,tail_line a z.a hp hd out,
      tail_line a z.b hp hd out,tail_line a z.c hp hd out,avg]
    ring
  have g : L.Good := direction h th
  refine ⟨L.height x,L.slope x,g x,fun l hl => ?_⟩
  change z.M*((z.value a.band i).height x-L.height x) +
    l*z.K*(L.height (x-d) - (L.height x-d*L.slope x)) ≤ _
  rw [e,sub_self,mul_zero,add_zero]
  refine (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg z.M)
    (sub_nonpos.mpr o)).trans ?_
  unfold Tariffs.amount Band.scaleX weight
  positivity

end
end Span
end Prophet58.Support
