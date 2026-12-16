import SkewCenter

/-! Support estimates for a reflection of arbitrary integer index sum. -/
open GolayDivision Finset
namespace GolaySkew
noncomputable section
set_option maxHeartbeats 5000000
set_option Elab.async false

lemma energy_eq_nat {x y : R} {w : ℕ} (h : x*rev x+y*rev y=(w:R)) :
    energy x+energy y=w := by
  have t:=congrArg (fun z : R => z 0) h
  exact t.trans (eval_nat w)

lemma card_neg (z : R) : (-z).support.card=z.support.card := by
  have e : (-z).support=z.support := by
    ext i
    rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff,Finsupp.neg_apply,neg_ne_zero]
  rw [e]

lemma dil_zero (x : R) : dilate x 0=x 0 := by simpa using dilate_even x 0

/-- The coefficient condition says that an integral combination of the
coefficients of y equals one. The ternary application constructs it explicitly. -/
theorem skew_estimate [DecompositionMonoid A] {x y u : R} {t : ℤ} {w : ℕ}
    (hu : (y*u) 0=1) (hs : skew t x) (hw : 0<w)
    (h : x*rev x+y*rev y=(w:R)) :
    ∃ m : ℕ, w=m*m ∧ 4*((x.support.card:ℤ)+y.support.card) ≤ 3*(w:ℤ)+2*m := by
  let f:=center t x
  let g:=dilate y
  let m:=(atOne g).natAbs
  have sk : rev f= -f := center_skew hs
  have gram : f*rev f + g*rev g=(w:R) := center_norm h
  have sq : w=m*m := weight_square sk gram
  have pos : 0<m := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at sq; omega)
  have hp : (g*dilate u) 0=1 := by
    unfold g
    rw [←map_mul,dil_zero,hu]
  rw [sq,Nat.cast_mul] at gram
  obtain ⟨a,b,j,he,hf,hg⟩:=factor_skew pos hp sk gram
  have cy : y.support.card=(a*a+b*b).support.card := by
    have yg : g.support.card=y.support.card := dilate_card y
    rw [←yg]
    rcases hg with hg|hg
    · rw [hg,shift_card]
    · rw [hg,card_neg,shift_card]
  have cx : x.support.card=(b*rev a-a*rev b).support.card := by
    rw [←hf]
    unfold f center
    rw [shift_card,dilate_card]
  refine ⟨m,sq,?_⟩
  rw [cx,cy,sq,Nat.cast_mul,←pow_two (m:ℤ),←energy_eq_nat he]
  exact support_bound a b

lemma content_sign {y : R} (h : ternary y) (nz : y≠0) :
    ∃ u : R, (y*u) 0=1 := by
  obtain ⟨i,hi⟩:=Finsupp.support_nonempty_iff.mpr nz
  refine ⟨AddMonoidAlgebra.single (-i) (y i),?_⟩
  rw [AddMonoidAlgebra.mul_single_apply]
  have nh:=Finsupp.mem_support_iff.mp hi
  rcases h i with v|v|v
  · simp [v]
  · contradiction
  · simp [v]

lemma skew_alternative [DecompositionMonoid A] {x y : R} {t : ℤ} {w : ℕ}
    (hx : ternary x) (hy : ternary y) (hs : skew t x)
    (h : x*rev x+y*rev y=(w:R)) : w=0 ∨ w=1 ∨ w=4 := by
  by_cases hz : w=0
  · exact Or.inl hz
  have nz : y≠0 := by
    intro ny
    have e:=weight_square (center_skew hs) (center_norm h)
    simp [ny] at e
    contradiction
  obtain ⟨u,hu⟩ := content_sign hy nz
  obtain ⟨m,eq,bound⟩ := skew_estimate hu hs (Nat.pos_of_ne_zero hz) h
  rw [←energy_sign hx,←energy_sign hy,energy_eq_nat h] at bound
  have l : (w:ℤ) ≤ 2*m := by omega
  have q : (w:ℤ)=(m:ℤ)*m := by exact_mod_cast eq
  have s : (m:ℤ)≤2 := by nlinarith
  have : m=0 ∨ m=1 ∨ m=2 := by omega
  rcases this with rfl|rfl|rfl <;> norm_num at eq <;> omega

#print axioms skew_estimate
#print axioms skew_alternative
end
end GolaySkew
