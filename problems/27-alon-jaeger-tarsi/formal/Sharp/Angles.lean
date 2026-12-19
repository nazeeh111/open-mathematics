import Generic.LocalPaths

/-!
# Complementary angles on the odd cyclic group

The scaled sine is a first difference of the cosine. On the chosen
half of the group it is strictly positive. Reverse the order of this
half to make the sum of the paired angles equal to pi + pi/p.
-/

namespace AJT.Weights.Path.Sharp
noncomputable section
variable {p h : ℕ} [Fact p.Prime] {z : ℝ}

def arg (a : Fin h) : ZMod p := ↑(a.val+1)
def sine (z : ℝ) (a : ZMod p) := wave z (a-1) - wave z (a+1)

lemma sine_neg (x : ZMod p) : sine z (-x) = -sine z x := by
  rw [sine,sine,show -x-1 = -(x+1) by ring,show -x+1 = -(x-1) by ring,
    wave_even,wave_even,neg_sub]

lemma sine_add (odd : p = 2*h+1) (root : C z (h+1) = C z h) (x y : ZMod p) :
    sine z (x+y) = sine z x * wave z y + wave z x * sine z y := by
  have a := wave_add z odd root (x-1) y
  have b := wave_add z odd root (x+1) y
  have c := wave_add z odd root x (y-1)
  have d := wave_add z odd root x (y+1)
  rw [show x-1+y=x+y-1 by ring,show x-1-y=x-(y+1) by ring] at a
  rw [show x+1+y=x+y+1 by ring,show x+1-y=x-(y-1) by ring] at b
  rw [show x+(y-1)=x+y-1 by ring] at c
  rw [show x+(y+1)=x+y+1 by ring] at d
  unfold sine
  linear_combination (a-b+c-d)/2

lemma arg_ne (odd : p = 2*h+1) (i : Fin h) : arg (p:=p) i ≠ 0 := by
  intro e
  have a := congrArg ZMod.val e
  rw [arg,ZMod.val_natCast_of_lt (by omega : i.val+1 < p), ZMod.val_zero] at a
  omega

lemma sine_pos (odd : p = 2*h+1) (root : C z (h+1) = C z h)
    (decr : ∀ i, i < h → C z (i+1) < C z i) (i : Fin h) :
    0 < sine z (arg (p:=p) i) := by
  rw [sine,arg,Nat.cast_succ,add_sub_cancel_right,← Nat.cast_succ,← Nat.cast_succ,
    wave_small z odd _ i.isLt.le,wave_next z odd root _ (by omega)]
  have a := decr i i.isLt
  by_cases e : i.val+1=h
  · rw [show i.val.succ.succ=h+1 by omega,root]
    rw [e] at a
    linarith
  linarith [decr (i.val+1) (by omega)]

def rev (i : Fin h) : Fin h := ⟨h-(i.val+1),by omega⟩

lemma pair_neg (odd : p = 2*h+1) (root : C z (h+1) = C z h)
    (decr : ∀ i, i < h → C z (i+1) < C z i) (i : Fin h) :
    wave z (arg (p:=p) i) / sine z (arg (p:=p) i) +
    wave z (arg (p:=p) (rev i)) / sine z (arg (p:=p) (rev i)) < 0 := by
  have x := sine_pos odd root decr i
  have y := sine_pos odd root decr (rev i)
  have hpos : 0 < sine z (h : ZMod p) := by
    have hi := i.isLt
    let j : Fin h := ⟨h-1, by omega⟩
    simpa only [arg,show j.val+1 = h by dsimp [j]; omega] using sine_pos odd root decr j
  have e : arg i + arg (rev i) = -(h : ZMod p) := by
    rw [arg,arg,eq_neg_iff_add_eq_zero,← Nat.cast_add,← Nat.cast_add,
      show i.val+1+((rev i).val+1)+h=p by unfold rev; dsimp; omega,ZMod.natCast_self]
  rw [div_add_div _ _ x.ne' y.ne']
  apply div_neg_of_neg_of_pos _ (mul_pos x y)
  rw [add_comm,← sine_add odd root,e,sine_neg]
  exact neg_neg_of_pos hpos

private lemma align (odd : p = 2*h+1) (b : ZMod p) (nb : b ≠ 0) :
    ∃ e : Fin h ≃ Fin h, ∀ i, arg i*b = arg (e i) ∨ arg i*b = -arg (e i) := by
  have ex (i : Fin h) : ∃ j : Fin h, arg i*b = arg j ∨ arg i*b = -arg j := by
    obtain ⟨k,le,v⟩ := half_nat odd (arg i*b)
    cases k with
    | zero =>
      have n := mul_ne_zero (arg_ne odd i) nb
      exact False.elim (n (by simpa using v))
    | succ k => exact ⟨⟨k,le⟩,v⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro i j e
    have t := hf i
    rw [e] at t
    have g : arg i*b = arg j*b ∨ arg i*b = -(arg j*b) := by
      rcases t with t|t <;> rcases hf j with v|v <;> simp [t,v]
    rcases g with g|g
    · have h₁ := congrArg ZMod.val (mul_right_cancel₀ nb g)
      rw [arg,arg,ZMod.val_natCast_of_lt (by omega : i.val+1<p),
        ZMod.val_natCast_of_lt (by omega : j.val+1<p)] at h₁
      exact Fin.ext (by omega)
    rw [← neg_mul] at g
    have h₁ := mul_right_cancel₀ nb g
    rw [arg,arg,eq_neg_iff_add_eq_zero,← Nat.cast_add] at h₁
    have h₂ := congrArg ZMod.val h₁
    rw [ZMod.val_natCast_of_lt (by omega : i.val+1+(j.val+1)<p),ZMod.val_zero] at h₂
    omega
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,rfl⟩),hf⟩

theorem pairing (odd : p = 2*h+1) (root : C z (h+1) = C z h)
    (decr : ∀ i, i < h → C z (i+1) < C z i) (b : ZMod p) (nb : b ≠ 0) :
    ∃ r : Fin h → Fin h, ∃ e : Fin h → ℝ, ∃ w : Fin h → ℝ,
      Function.Involutive r ∧ (∀ i, e i * e i = 1) ∧ (∀ i, 0 < w i) ∧
      (∀ i, w i * e i * sine z (arg i * b) = 1) ∧
      (∀ i, w i * wave z (arg i * b) + w (r i) * wave z (arg (r i) * b) < 0) := by
  obtain ⟨f,hf⟩ := align odd b nb
  let r (i : Fin h) := f.symm (rev (f i))
  let e (i : Fin h) : ℝ := if arg i*b = arg (f i) then 1 else -1
  let w (i : Fin h) := (sine z (arg (p:=p) (f i)))⁻¹
  have ew (i : Fin h) : e i*sine z (arg i*b) = sine z (arg (p:=p) (f i)) ∧
      wave z (arg i*b) = wave z (arg (p:=p) (f i)) := by
    by_cases h : arg i*b = arg (f i)
    · simp [e,h]
    have g := (hf i).resolve_left h
    rw [show e i = -1 from if_neg h,g,sine_neg,wave_even]
    simp
  refine ⟨r,e,w,?_,?_,?_,?_,?_⟩
  · intro i
    have t (j : Fin h) : rev (rev j) = j := by apply Fin.ext; simp only [rev]; omega
    simp [r,t]
  · intro i
    unfold e
    split <;> norm_num
  · intro i
    exact inv_pos.mpr (sine_pos odd root decr _)
  · intro i
    rw [mul_assoc,(ew i).1]
    exact inv_mul_cancel₀ (sine_pos odd root decr _).ne'
  intro i
  rw [(ew i).2,(ew (r i)).2]
  simpa only [w,r,Equiv.apply_symm_apply,div_eq_inv_mul] using pair_neg odd root decr (f i)

#print axioms pairing
end
end AJT.Weights.Path.Sharp
