import SampleSplits
import SampleExtend

/-! On the 214 by 116 board a separate choice of integer heights at
each pair of scales misses the obstruction. In fact the choice can depend
on just the horizontal scale, and there are only two choices to make. -/

namespace PalletLoading.Support.Sampling

def AtScale (W u v k : ℕ) (z : ℝ) (C : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, ∀ t : ℝ, 0≤t → t<1 → Supports W u v z ((p:ℝ)+t) →
    k*z ≤ (1-t)*C p+t*C (p+1)

/-- At each pair of scales one can choose fresh integers satisfying
all crossing constraints and the two demands at that pair. -/
def Separate (W H u v k l : ℕ) : Prop :=
  ∀ z w : ℝ, 0≤z → 0≤w → ∃ C D : ℕ → ℕ,
    (∀ p q : ℕ, W/u≤p → H/u≤q → C p+D q≤p*q) ∧
      AtScale W u v k z C ∧ AtScale H u v l w D

theorem RealTable.separate {W H u v k l : ℕ} (h : RealTable W H u v k l) :
    Separate W H u v k l := by
  obtain ⟨C,D,b,x,y⟩ := h
  exact fun z w hz hw =>
    ⟨C,D,b,fun p t => x z p t hz,fun q t => y w q t hw⟩

namespace Rectangle

/-- With 17 as unit, the single pair of tables with first entries
14, 21 and 57, 70 works at every scale. -/
theorem joint_seventeen : RealTable 214 116 17 11 28 104 := by
  apply (first_iff (by decide) (by decide) (by decide) (by decide)).mpr
  refine ⟨⟨14,21,?_,?_,?_⟩,⟨57,70,?_,?_,?_⟩⟩
  · intro w q t _ _ _ f
    have a := f 6 1 (by decide)
    have b := f 1 9 (by decide)
    norm_num at a b ⊢
    linarith
  · intro w q t _ _ _ f
    have a := f 6 1 (by decide)
    have b := f 1 9 (by decide)
    norm_num at a b ⊢
    linarith
  · intro z t _ _ _ f
    have a := f 10 4 (by decide)
    norm_num at a ⊢
    linarith
  · intro z p t _ _ _ f
    have a := f 10 4 (by decide)
    have b := f 0 19 (by decide)
    norm_num at a b ⊢
    linarith
  · intro z p t _ _ _ f
    have a := f 10 4 (by decide)
    norm_num at a ⊢
    linarith
  · intro w t _ _ _ f
    have a := f 6 1 (by decide)
    have b := f 1 9 (by decide)
    norm_num at a b ⊢
    linarith

variable {p q d e : ℕ} {z : ℝ}

private def Pick (z : ℝ) (d e : ℕ) : Prop :=
  (10*z≤17 ∧ d=33 ∧ e=53) ∨ (17≤10*z ∧ d=32 ∧ e=54)

private theorem cross (s : Pick z d e) (hp : 19≤p) (hq : 10≤q) :
    dual 10 d e p + extend 10 19 d e q ≤ p*q := by
  by_cases h : q=10
  · subst q
    rcases s with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> simp [dual,extend] <;> omega
  have more : p*11+(q-11)*19≤p*q := by
    have a := Nat.mul_le_mul_left (q-11) hp
    have g := Nat.mul_le_mul_left p (show 11≤q by omega)
    rw [Nat.sub_mul q 11 p,mul_comm q p,mul_comm 11 p] at a
    omega
  rw [extend,if_neg h]
  rcases s with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> unfold dual <;> omega

private theorem columns (s : Pick z d e) :
    AtScale 214 11 17 104 z (dual 10 d e) := by
  intro p t ht lt f
  have hp : 19≤p := f.floor lt
  have x := f 0 12 (by decide)
  have y := f 4 10 (by decide)
  have u := f 19 0 (by decide)
  norm_num at x y u
  have a : 104*z+d≤10*((p:ℝ)+t) ∧ 104*z+e≤11*((p:ℝ)+t) := by
    rcases s with ⟨b,rfl,rfl⟩|⟨b,rfl,rfl⟩ <;> norm_num <;> constructor <;> linarith
  have lines :
      (dual 10 d e p+d=10*p ∧ dual 10 d e (p+1)+d=10*(p+1)) ∨
      (dual 10 d e p+e=11*p ∧ dual 10 d e (p+1)+e=11*(p+1)) := by
    rcases s with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> unfold dual <;> omega
  have along (n c : ℕ)
      (lo : 104*z+c≤n*((p:ℝ)+t))
      (left : dual 10 d e p+c=n*p) (right : dual 10 d e (p+1)+c=n*(p+1)) :
      (104:ℝ)*z ≤ (1-t)*dual 10 d e p+t*dual 10 d e (p+1) := by
    have g : (dual 10 d e p:ℝ)+c=n*(p:ℝ) := by exact_mod_cast left
    have h : (dual 10 d e (p+1):ℝ)+c=n*((p:ℝ)+1) := by exact_mod_cast right
    linarith only [lo,g,congrArg (fun b : ℝ => b*t) g,congrArg (fun b : ℝ => b*t) h]
  rcases lines with h|h
  · simpa using along 10 d (by simpa using a.1) h.1 h.2
  · simpa using along 11 e (by simpa using a.2) h.1 h.2

private theorem rows (s : Pick z d e) (w : ℝ) :
    AtScale 116 11 17 28 w (extend 10 19 d e) := by
  intro q t ht lt f
  have hq : 10≤q := f.floor lt
  have x := f 9 1 (by decide)
  have y := f 1 6 (by decide)
  norm_num at x y
  rcases eq_or_lt_of_le hq with eq|big
  · subst q
    rcases s with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;>
      norm_num [extend] at x y ⊢ <;> linarith
  · have g : (11:ℝ)≤q := by exact_mod_cast (show 11≤q from big)
    have a : (extend 10 19 d e q:ℝ)=e+((q:ℝ)-11)*19 := by
      rw [extend,if_neg (by omega),Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega)]
      norm_num
    have b : (extend 10 19 d e (q+1):ℝ)=e+((q:ℝ)+1-11)*19 := by
      rw [extend,if_neg (by omega),Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega)]
      norm_num
    rw [a,b]
    rcases s with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> norm_num <;> linarith

/-- For the first unit, change just once as z crosses 17/10. -/
theorem separate_eleven : Separate 214 116 11 17 104 28 := by
  intro z w _ _
  obtain ⟨d,e,g⟩ : ∃ d e, Pick z d e := by
    rcases le_total (10*z) 17 with h|h
    · exact ⟨33,53,Or.inl ⟨h,rfl,rfl⟩⟩
    · exact ⟨32,54,Or.inr ⟨h,rfl,rfl⟩⟩
  exact ⟨_,_,fun _ _ hp hq => cross g hp hq,columns g,rows g w⟩

theorem distinction :
    Separate 214 116 11 17 104 28 ∧ Separate 214 116 17 11 28 104 ∧
      ¬RealTable 214 116 11 17 104 28 := by
  refine ⟨separate_eleven,joint_seventeen.separate,?_⟩
  intro h
  have g := short rfl ((real_iff (by decide) (by decide)).mp h)
  omega

end Rectangle
#print axioms RealTable.separate
#print axioms Rectangle.joint_seventeen
#print axioms Rectangle.separate_eleven
#print axioms Rectangle.distinction
end PalletLoading.Support.Sampling
