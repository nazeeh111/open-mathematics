import MatrixWeights.Wave
import Mathlib.Algebra.Field.ZMod

/-!
# A scalar frame from short cyclic gaps

This is the criterion of Peng and Wu, here proved for the real recurrence
used in the matrix certificates. We construct a positive dependence on
three translates through each letter, then sum the dependences.
-/
open Finset
noncomputable section
namespace AJT.Weights

variable {p h : ℕ} [NeZero p] {z : ℝ}

def turn (z : ℝ) (x : ZMod p) := wave z (x-1) - wave z (x+1)

lemma turn_neg (x : ZMod p) : turn z (-x) = -turn z x := by
  unfold turn
  rw [show -x-1 = -(x+1) by ring, show -x+1 = -(x-1) by ring,
    wave_even,wave_even,neg_sub]

variable (odd : p = 2*h+1) (eq : C z (h+1) = C z h)

include odd eq in
lemma turn_pos (dec : ∀ i, i < h → C z (i+1) < C z i) (x : ZMod p)
    (x0 : 0 < x.val) (xh : x.val ≤ h) : 0 < turn z x := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero x0.ne'
  have hx : x = (↑(n+1) : ZMod p) := by
    rw [← Nat.succ_eq_add_one,← hn,ZMod.natCast_zmod_val]
  have hi := dec n (by omega)
  have hj : C z (n+2) ≤ C z (n+1) := by
    by_cases e : n+1 = h
    · rw [show n+2 = h+1 by omega,e,eq]
    exact (dec (n+1) (by omega)).le
  rw [turn,hx, ← Nat.cast_succ, Nat.cast_succ n, add_sub_cancel_right,
    wave_small z odd _ (by omega),wave_next z odd eq _ (by omega)]
  linarith

include odd eq in
lemma turn_add (x y : ZMod p) :
    turn z (x+y) + turn z (x-y) = 2 * wave z y * turn z x := by
  unfold turn
  rw [show x+y-1 = x-1+y by ring,show x+y+1=x+1+y by ring,
    show x-y-1=x-1-y by ring,show x-y+1=x+1-y by ring]
  linear_combination wave_add z odd eq (x-1) y - wave_add z odd eq (x+1) y

include odd eq in
lemma turn_identity (x y t : ZMod p) :
    turn z (y-x)*wave z t + turn z (-y)*wave z (x+t) + turn z x*wave z (y+t) = 0 := by
  have a := turn_add odd eq (y-x) t
  have b := turn_add odd eq (-y) (x+t)
  have c := turn_add odd eq x (y+t)
  rw [show x-(y+t) = -(y-x+t) by ring,turn_neg,
    show x+(y+t) = -(-y-(x+t)) by ring,turn_neg] at c
  rw [show -y+(x+t) = -(y-x-t) by ring,turn_neg] at b
  linarith only [a,b,c]

/-- The condition is imposed for all translations of every dilate. -/
def Escapes (A : Finset (ZMod p)) : Prop :=
  ∀ b : ZMod p, b ≠ 0 → ∀ x : ZMod p, ∃ a ∈ A, p / 2 < (a*b-x).val

omit [NeZero p] in
private lemma forward {a b : ZMod p} [NeZero p] (ho : p = 2*h+1)
    (hb : h < (a-b).val) : 0 < (b-a).val ∧ (b-a).val ≤ h := by
  have hn : a-b ≠ 0 := by intro e; rw [e,ZMod.val_zero] at hb; omega
  have hu := ZMod.val_lt (a-b)
  rw [← neg_sub, ZMod.neg_val,if_neg hn]
  omega

include odd in
lemma neighbours {A : Finset (ZMod p)} (esc : Escapes A) {b : ZMod p} (hb : b ≠ 0)
    (a : A) : ∃ i j : A, let x := i.val*b-a.val*b
                         let y := j.val*b-a.val*b
                         (0 < x.val ∧ x.val ≤ h) ∧ (0 < (-y).val ∧ (-y).val ≤ h) ∧
                         (0 < (y-x).val ∧ (y-x).val ≤ h) := by
  let f (i : ZMod p) := (i*b-a.val*b).val
  have step (x : ZMod p) : ∃ i ∈ A, h < (i*b-x).val := by
    rw [show h=p/2 by omega]
    exact esc b hb x
  let S := A.filter (fun i => h < f i)
  obtain ⟨a',ha',lt⟩ := step (a.val*b)
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image f ⟨a',mem_filter.mpr ⟨ha',lt⟩⟩
  obtain ⟨ha,hj'⟩ := mem_filter.mp hj
  obtain ⟨i,hi,hij⟩ := step (j*b)
  let x := i*b-a.val*b
  let y := j*b-a.val*b
  change h < y.val at hj'
  rw [show i*b-j*b = x-y by unfold x y; ring] at hij
  have hxy : x.val < y.val := by
    by_contra! notlt
    rw [ZMod.val_sub notlt] at hij
    have := ZMod.val_lt x
    omega
  have small : x.val ≤ h := by
    by_contra! big
    exact (not_le_of_gt hxy) (hmin i (mem_filter.mpr ⟨hi,big⟩))
  have neg := forward odd (a := y) (b := 0) (by simpa using hj')
  rw [zero_sub] at neg
  have hdiff := forward odd hij
  refine ⟨⟨i,hi⟩, ⟨j,ha⟩, ⟨?_,small⟩,neg,hdiff⟩
  change 0 < x.val
  rw [ZMod.val_sub hxy.le] at hdiff
  omega

include odd eq in
private lemma triangle {A : Finset (ZMod p)} (esc : Escapes A)
    (dec : ∀ i, i < h → C z (i+1) < C z i) {b : ZMod p} (hb : b ≠ 0)
    (a : A) : ∃ f : A → ℝ, 0 < f a ∧ (∀ i, 0 ≤ f i) ∧
      ∀ t, ∑ i, f i * wave z (i.val*b+t) = 0 := by
  classical
  obtain ⟨i,j,hx,hy,hxy⟩ := neighbours odd esc hb a
  let x := i.val*b-a.val*b
  let y := j.val*b-a.val*b
  have u : 0 < turn z x := turn_pos odd eq dec x hx.1 hx.2
  have v : 0 < turn z (-y) := turn_pos odd eq dec _ hy.1 hy.2
  have w : 0 < turn z (y-x) := turn_pos odd eq dec _ hxy.1 hxy.2
  let pick (k : A) (r : ℝ) (l : A) := if l = k then r else 0
  have nn (k : A) {r : ℝ} (hr : 0 < r) (l : A) : 0 ≤ pick k r l := by
    unfold pick
    split <;> first | exact hr.le | exact le_rfl
  refine ⟨fun l => pick a (turn z (y-x)) l + pick i (turn z (-y)) l +
    pick j (turn z x) l, ?_,fun l => add_nonneg (add_nonneg (nn a w l) (nn i v l)) (nn j u l),?_⟩
  · have ap : 0 < pick a (turn z (y-x)) a := by simpa [pick] using w
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ap (nn i v a)) (nn j u a)
  intro t
  have H := turn_identity odd eq x y (a.val*b+t)
  rw [show x+(a.val*b+t) = i.val*b+t by unfold x; ring,
    show y+(a.val*b+t) = j.val*b+t by unfold y; ring] at H
  simpa [pick,add_mul,ite_mul,sum_add_distrib] using H

omit [NeZero p] in
theorem of_escapes [Fact p.Prime] (A : Finset (ZMod p)) (hp : 3 ≤ p)
    (odd : p = 2*h+1) (esc : Escapes A) (cost : A.card^2 < p)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ZMod p)) (hm : IsUnit M) (α β : ι → ZMod p) :
    ∃ x : ι → ZMod p, (∀ i, x i ≠ α i) ∧ (∀ i, M.mulVec x i ≠ β i) := by
  obtain ⟨z,zlt,he,dec⟩ := decreasing_root h (by omega)
  obtain ⟨a,ha,_⟩ := esc 1 one_ne_zero 0
  haveI : Nonempty (↥A) := ⟨⟨a,ha⟩⟩
  let B : Frame (ZMod p) A Unit := {
    C := wave z
    mean := wave_mean z odd he zlt.ne
    unit := wave_zero z
    letter := Subtype.val
    u := fun _ _ => 1
    v := fun i _ => if i.val = a then 1 else 0
    dual := by
      intro i j
      have H (l : A) : l.val = a ↔ l = ⟨a,ha⟩ :=
        ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
      simp [H]
    cancel := by
      intro b hb
      choose f pos nn zero using triangle odd he esc dec hb
      refine ⟨fun i => ∑ j, f j i,fun _ _ => 1,
        fun i => sum_pos' (fun j _ => nn j i) ⟨i,mem_univ i,pos i⟩,
        fun _ _ => Iff.rfl,?_⟩
      intro _ _ t
      simp only [mul_one,sum_mul]
      rw [sum_comm]
      exact sum_eq_zero fun j _ => zero j t }
  exact B.matrix (by simpa [ZMod.card] using cost) M hm α β

end AJT.Weights
