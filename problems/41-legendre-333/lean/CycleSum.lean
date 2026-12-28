import Legendre
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
A cyclic identity for the coefficient of the quadratic term in the
minority positions. The implication from a Legendre pair uses only the
invariance of its triple sums under multiplication by ten. The statements
about turning and adding words are over the three-element field.
-/
namespace Legendre.CycleSum
open Finset
abbrev I := ZMod 333
abbrev F := ZMod 3
abbrev Row := I → F
abbrev D : I := 111

set_option maxHeartbeats 3000000

def triple (x : Row) (i : I) := x i + x (i + D) + x (i - D)
def kick (x : Row) (i : I) := x (i + D) - x (i - D)
def bil (x y : Row) (s : I) := ∑ i, x i * kick y (i+s)
def turn (u : I) (x : Row) : Row := fun i => x (u*i)
def stable (x : Row) : Prop := ∀ i, triple x (10*i) = triple x i
def slopeSum (x : Row) (i : I) :=
  kick x i + kick x (10*i) + kick x (100*i)
def test (x : Row) (s : I) :=
  ∑ i, x i * (slopeSum x (i+s) - slopeSum x (i-s))
def lift (x : I → ℤ) : Row := fun i => (x i : F)

theorem trans (v : I → F) (a : I) :
    (∑ i, v (i+a)) = ∑ i, v i := Equiv.sum_comp (Equiv.addRight a) v

def start (i : I) : F := if i.val < 111 then 1 else 0

set_option maxRecDepth 16000 in
theorem one_start : ∀ i, start i + start (i-D) + start (i+D) = 1 := by decide

theorem collapse (x g : Row) (hg : ∀ i, g (i+D) = g i) :
    (∑ i, x i * g i) = ∑ i, start i * (triple x i * g i) := by
  have hg' (i : I) : g (i-D) = g i := by simpa using (hg (i-D)).symm
  have a : (∑ i, start i * (x (i+D) * g i)) =
      ∑ i, start (i-D) * (x i * g i) := by
    rw [← trans (fun i => start (i-D) * (x i * g i)) D]
    simp only [add_sub_cancel_right,hg]
  have b : (∑ i, start i * (x (i-D) * g i)) =
      ∑ i, start (i+D) * (x i * g i) := by
    rw [← trans (fun i => start (i+D) * (x i * g i)) (-D)]
    simp only [← sub_eq_add_neg,sub_add_cancel,hg']
  calc
    _ = ∑ i, (start i + start (i-D) + start (i+D)) * (x i * g i) := by
      simp only [one_start,one_mul]
    _ = ∑ i, start i * (triple x i * g i) := by
      simp only [triple,add_mul,mul_add,sum_add_distrib,a,b]

theorem shift_kick (x : Row) (i : I) :
    kick x (i+D) = kick x i - triple x i := by
  have h : D + D = -D := by decide
  have hz (v : F) : v+v+v=0 := by revert v; decide
  unfold kick triple
  rw [add_assoc i D D,h,← sub_eq_add_neg,add_sub_cancel_right]
  linear_combination hz (x (i-D))

theorem vanish (x : Row) (s : I) (h : ∀ i, triple x i = 0) : bil x x s = 0 := by
  have hg (i : I) : kick x (i+D+s) = kick x (i+s) := by
    rw [add_right_comm i D s,shift_kick,h,sub_zero]
  rw [bil,collapse x (fun i => kick x (i+s)) hg]
  simp [h]

theorem reverse (x y : Row) (s : I) :
    bil y x s = -(∑ i, x i * kick y (i-s)) := by
  have step (d : I) : (∑ i, y i * x (i+s+d)) = ∑ i, x i * y (i-s-d) := by
    rw [← trans (fun i => x i * y (i-s-d)) (s+d)]
    refine sum_congr rfl (fun i _ => ?_)
    have a : i + (s+d) - s - d = i := by abel
    rw [a,add_assoc,mul_comm]
  unfold bil kick
  simp only [mul_sub,sum_sub_distrib]
  simp only [sub_eq_add_neg]
  rw [step D, step (-D)]
  simp only [sub_eq_add_neg, neg_neg, neg_add_rev]

theorem polar (x y : Row) (s : I) (h : ∀ i, triple y i = triple x i) :
    bil x y s + bil y x s = bil x x s + bil y y s := by
  have hx : ∀ i, triple (y-x) i = 0 := by
    intro i
    have q := h i
    unfold triple at *
    simp only [Pi.sub_apply]
    linear_combination q
  have v := vanish (y-x) s hx
  have z : bil (y-x) (y-x) s =
      bil y y s - bil y x s - (bil x y s - bil x x s) := by
    unfold bil
    simp only [← sum_sub_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [kick,Pi.sub_apply]
    ring
  rw [z] at v
  linear_combination -v

theorem turn_kick (u : I) (hu : u*D = D) (x : Row) (i : I) :
    kick (turn u x) i = kick x (u*i) := by
  simp only [turn,kick,mul_add,mul_sub,hu]

theorem turn_triple (u : I) (hu : u*D = D) (x : Row) (i : I) :
    triple (turn u x) i = triple x (u*i) := by
  simp only [turn,triple,mul_add,mul_sub,hu]

theorem turn_bil (u v : I) (hu : u*D = D) (hv : u*v=1) (x : Row) (s : I) :
    bil (turn u x) (turn u x) s = bil x x (u*s) := by
  let e : Equiv.Perm I := {
    toFun := fun i => u*i
    invFun := fun i => v*i
    left_inv := by intro i; dsimp; rw [← mul_assoc,mul_comm v, hv, one_mul]
    right_inv := by intro i; dsimp; rw [← mul_assoc,hv,one_mul] }
  unfold bil
  rw [← Equiv.sum_comp e (fun i => x i * kick x (i + u*s))]
  apply sum_congr rfl
  intro i _
  rw [turn_kick u hu,mul_add]
  rfl

theorem cycle_formula (x : Row) (h : stable x) (s : I) :
    test x s = bil x x s + bil x x (10*s) + bil x x (100*s) := by
  have ten : (10 : I)*D = D := by decide
  have hun : (100 : I)*D = D := by decide
  have h1 (i : I) : triple (turn 10 x) i = triple x i :=
    (turn_triple 10 ten x i).trans (h i)
  have h2 (i : I) : triple (turn 100 x) i = triple x i := by
    rw [turn_triple 100 hun, show (100:I) = 10*10 by decide,mul_assoc,h (10*i),h]
  have z (v : F) : v+v+v=0 := by revert v; decide
  have e : test x s =
      bil x x s + bil x x s + (bil x (turn 10 x) s + bil (turn 10 x) x s) +
      (bil x (turn 100 x) s + bil (turn 100 x) x s) := by
    rw [reverse x x s,reverse x (turn 10 x),reverse x (turn 100 x)]
    -- Keep one copy of bil x x in its original orientation.
    have aux := reverse x x s
    rw [← aux]
    conv_rhs => lhs; lhs; rhs; rw [reverse x x s]
    unfold test slopeSum bil
    simp only [turn_kick 10 ten,turn_kick 100 hun,← sum_neg_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [e,polar x _ s h1,polar x _ s h2,turn_bil 10 100 ten (by decide),
      turn_bil 100 10 hun (by decide)]
  linear_combination z (bil x x s)

theorem measure (x : I → ℤ) (s : I) :
    bil (lift x) (lift x) s = ((corr x (s+D)-corr x (s-D) : ℤ) : F) := by
  unfold bil kick lift corr
  simp only [Int.cast_sub,Int.cast_sum,Int.cast_mul,mul_sub,sum_sub_distrib,
    add_assoc,add_sub_assoc]

theorem score {a b : I → ℤ} (h : IsPair a b) (s u : I)
    (hu : u*D = D) (v : I) (hv : u*v = 1) :
    bil (lift a) (lift a) (u*s) + bil (lift b) (lift b) (u*s) =
    bil (lift a) (lift a) s + bil (lift b) (lift b) s := by
  have inj (x : I) : u*x=0 ↔ x=0 := by
    constructor
    · intro h0
      have := congrArg (fun y => v*y) h0
      simpa only [← mul_assoc, mul_comm v u, hv, one_mul, mul_zero] using this
    · intro h0; rw [h0,mul_zero]
  have eq (t : I) : corr a (u*t) + corr b (u*t) = corr a t + corr b t := by
    simp only [pair_corr h,inj]
  have e := eq (s+D)
  have f := eq (s-D)
  rw [mul_add,hu] at e
  rw [mul_sub,hu] at f
  rw [measure,measure,measure,measure,← Int.cast_add,← Int.cast_add]
  congr 1
  linear_combination e-f

theorem necessary {a b : I → ℤ} (h : IsPair a b)
    (ha : stable (lift a)) (hb : stable (lift b)) (s : I) :
    test (lift a) s + test (lift b) s = 0 := by
  rw [cycle_formula _ ha,cycle_formula _ hb]
  have p := score h s 10 (by decide) 100 (by decide)
  have q := score h s 100 (by decide) 10 (by decide)
  have z (v : F) : v+v+v=0 := by revert v; decide
  linear_combination p + q + z (bil (lift a) (lift a) s + bil (lift b) (lift b) s)

/-- Moving the representative inside the same triple never changes the
quadratic coefficient if the triple sums are preserved. -/
theorem constant_on_triples (x : Row) (h : stable x) (i : I) :
    slopeSum x (i+D) = slopeSum x i := by
  have ten : (10 : I)*D = D := by decide
  have hun : (100 : I)*D = D := by decide
  have r : triple x (100*i) = triple x i := by
    rw [show (100:I) = 10*10 by decide,mul_assoc,h (10*i),h]
  have z (v : F) : v+v+v=0 := by revert v; decide
  unfold slopeSum
  rw [mul_add,mul_add,ten,hun,shift_kick,shift_kick,shift_kick,h i,r]
  linear_combination -z (triple x i)

theorem constant_on_cycles (x : Row) (i : I) :
    slopeSum x (10*i) = slopeSum x i := by
  have f : (100:I)*10 = 1 := by decide
  have g : (10:I)*10 = 100 := by decide
  unfold slopeSum
  rw [← mul_assoc,← mul_assoc,g,f,one_mul]
  ring

/-- A mixed triple has majority sign R and its exceptional sign at p.
Only the entries at depths one and two enter the moment. -/
def mixed (x : Row) (i : I) (R p : F) : Prop :=
  x i = (if p=0 then -R else R) ∧
  x (i+D) = (if p=1 then -R else R) ∧
  x (i-D) = (if p=2 then -R else R)

theorem local_kick (x : Row) (i : I) (R p : F) (h : mixed x i R p) :
    kick x i = R*p := by
  rw [kick,h.2.1,h.2.2]
  have arith : ∀ (a b : F), (if b=1 then -a else a) - (if b=2 then -a else a) = a*b := by decide
  exact arith R p

theorem regular_iff (x : Row) (i : I) (R p q r : F) (hr : R ≠ 0)
    (h₀ : mixed x i R p) (h₁ : mixed x (10*i) R q) (h₂ : mixed x (100*i) R r) :
    slopeSum x i = 0 ↔ q-p = r-q ∧ r-q = p-r := by
  rw [slopeSum,local_kick _ _ _ _ h₀,local_kick _ _ _ _ h₁,local_kick _ _ _ _ h₂]
  have arith : ∀ (a b c d : F), a ≠ 0 →
      (a*b+a*c+a*d=0 ↔ c-b=d-c ∧ d-c=b-d) := by decide
  exact arith R p q r hr

theorem physical (x : Row) (h : stable x) (s : I) :
    test x s =
      ∑ i, start i * (triple x i * (slopeSum x (i+s) - slopeSum x (i-s))) := by
  let g (i : I) := slopeSum x (i+s) - slopeSum x (i-s)
  have hg (i : I) : g (i+D) = g i := by
    unfold g
    rw [add_right_comm i D s,show i+D-s=i-s+D by abel,
        constant_on_triples x h,constant_on_triples x h]
  exact collapse x g hg

end Legendre.CycleSum
