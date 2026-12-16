import CyclicGeometry

/-! Balanced binary words on an arbitrary rectangular index set. -/
namespace PalletLoading.Balanced
open Cyclic

def F (w d i : ℕ) : ℤ := ((i*d/w : ℕ) : ℤ)
def G (w d i : ℕ) : ℤ := (i : ℤ) - F w d i

variable {w d h a b c x y W H : ℕ}

theorem monotone_F (w d : ℕ) : Monotone (F w d) := by
  intro i j hij
  unfold F
  exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul_right d hij)

theorem upper_step (hw : 0<w) (hd : d≤w) (i : ℕ) :
    F w d (i+1) ≤ F w d i+1 := by
  have h : (i+1)*d ≤ i*d + w*1 := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_one]
    omega
  have e := Nat.div_le_div_right (c:=w) h
  rw [Nat.add_mul_div_left _ _ hw] at e
  unfold F
  omega

theorem monotone_G (hw : 0<w) (hd : d≤w) : Monotone (G w d) := by
  apply monotone_nat_of_le_succ
  intro i
  have := upper_step hw hd i
  unfold G
  omega

theorem line_F (hw : 0<w) (d i : ℕ) :
    F w d (w+i) - F w d i = d := by
  unfold F
  rw [Nat.add_mul,Nat.add_comm (w*d),Nat.add_mul_div_left _ _ hw]
  omega

theorem line_G (hw : 0<w) (hq : h*w≤h*d+y*w) (j : ℕ) :
    G w d (h+j)-G w d j ≤ y := by
  have ht : h+j*d/w ≤ ((h+j)*d+w*y)/w := by
    rw [Nat.le_div_iff_mul_le hw,Nat.add_mul,Nat.add_mul, Nat.mul_comm w y]
    have := Nat.div_mul_le_self (j*d) w
    omega
  rw [Nat.add_mul_div_left _ _ hw] at ht
  unfold G F
  omega

theorem jumps (hw : 0<w) (hd : d≤w) (a c i j : ℕ) :
    let u := edge (F w d) a c (i+1) j - edge (F w d) a c i j
    let v := edge (G w d) a c (j+1) i - edge (G w d) a c j i
    (u=a ∧ v=↑(a+c)) ∨ (u=↑(a+c) ∧ v=a) := by
  have hf : F w d (i+1+j) = F w d (i+j) ∨ F w d (i+1+j) = F w d (i+j)+1 := by
    have h₁ := monotone_F w d (show i+j≤i+1+j by omega)
    have h₂ := upper_step hw hd (i+j)
    rw [show i+1+j = i+j+1 by omega] at h₁ ⊢
    omega
  dsimp only [edge,G]
  rw [Nat.add_comm j i,show j+1+i=i+1+j by omega]
  rcases hf with he|he
  · left; rw [he]; push_cast
    constructor <;> ring
  · right; rw [he]; push_cast
    constructor <;> ring

theorem word_packing (a c w h d y : ℕ) (hw : 0<w) (hd : d≤w)
    (hq : h*w≤h*d+y*w) (sizeW : w*a+c*d≤W) (sizeH : h*a+c*y≤H) :
    RealPacks W H a (a+c) (w*h) := by
  classical
  have hf := monotone_F w d
  have hg := monotone_G hw hd
  have hc : Fintype.card (Fin w × Fin h) = w*h := by simp
  let v := (Fintype.equivFinOfCardEq hc).symm
  let i (q : Fin (w*h)) := (v q).1.val
  let j (q : Fin (w*h)) := (v q).2.val
  let X := edge (F w d) a c
  let Y := edge (G w d) a c
  refine ⟨fun q => X (i q+1) (j q) - X (i q) (j q),
          fun q => Y (j q+1) (i q) - Y (j q) (i q),
          fun q => jumps hw hd a c (i q) (j q),
          (real_packing_iff_integer _ _ _ _).mpr ?_⟩
  refine ⟨fun q => X (i q) (j q),fun q => Y (j q) (i q), ?_, ?_⟩
  · intro q
    have hi : i q < w := (v q).1.isLt
    have hj : j q < h := (v q).2.isLt
    have xp : X 0 (j q) = 0 := by simp [X,edge]
    have yp : Y 0 (i q) = 0 := by simp [Y,edge]
    have xl : 0 ≤ X (i q) (j q) :=
      le_trans xp.symm.le (edge_mono hf a c (j q) (Nat.zero_le _))
    have yl : 0 ≤ Y (j q) (i q) :=
      le_trans yp.symm.le (edge_mono hg a c (i q) (Nat.zero_le _))
    have xr : X (i q+1) (j q) ≤ (W : ℤ) := by
      apply le_trans (edge_mono hf a c (j q) hi)
      dsimp only [edge]
      rw [line_F hw]
      exact_mod_cast sizeW
    have yr : Y (j q+1) (i q) ≤ (H : ℤ) := by
      apply le_trans (edge_mono hg a c (i q) hj)
      dsimp only [edge]
      have hq' := mul_le_mul_of_nonneg_left (line_G hw hq (i q)) (Nat.cast_nonneg c)
      have final : (h:ℤ)*a + (c:ℤ)*y ≤ (H:ℤ) := by exact_mod_cast sizeH
      exact (add_le_add_left hq' ((h:ℤ)*a)).trans final
    change 0 ≤ X (i q) (j q) ∧ 0 ≤ Y (j q) (i q) ∧
      X (i q) (j q) + (X (i q+1) (j q)-X (i q) (j q)) ≤ (W:ℤ) ∧
      Y (j q) (i q) + (Y (j q+1) (i q)-Y (j q) (i q)) ≤ (H:ℤ)
    exact ⟨xl,yl,by omega,by omega⟩
  · intro q r ne
    have hne : i q ≠ i r ∨ j q ≠ j r := by
      by_cases hi : i q = i r
      · right
        intro hj
        exact ne (v.injective (Prod.ext (Fin.ext hi) (Fin.ext hj)))
      · exact .inl hi
    have sep := prefix_separated hf hg (fun _ => rfl) a c a c hne
    change X (i q) (j q) + (X (i q+1) (j q) - X (i q) (j q)) ≤ X (i r) (j r) ∨
      X (i r) (j r) + (X (i r+1) (j r)-X (i r) (j r)) ≤ X (i q) (j q) ∨
      Y (j q) (i q) + (Y (j q+1) (i q)-Y (j q) (i q)) ≤ Y (j r) (i r) ∨
      Y (j r) (i r) + (Y (j r+1) (i r)-Y (j r) (i r)) ≤ Y (j q) (i q)
    simpa only [add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right, X,Y] using sep

theorem suffices_count (hab : a<b)
    (hw : 0<W/a) (hq : H/a*(W/a) ≤ H/a*(W%a/(b-a))+W/a*(H%a/(b-a))) :
    RealPacks W H a b (W/a*(H/a)) := by
  let w := W/a
  let h := H/a
  let c := b-a
  let x := W%a/c
  let y := H%a/c
  let d := min w x
  have low : h*w≤h*d+y*w := by
    by_cases hh : w≤x
    · rw [show d=w from min_eq_left hh]
      omega
    · rw [show d=x from min_eq_right (by omega),Nat.mul_comm y w]
      exact hq
  have fits (Z : ℕ) : Z/a*a + c*(Z%a/c) ≤ Z := by
    have hlim := Nat.mul_div_le (Z%a) c
    have hdiv := Nat.div_add_mod Z a
    rw [Nat.mul_comm (Z/a)]
    omega
  have fw : w*a+c*d≤W :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left c (min_le_right w x)) (w*a)).trans (fits W)
  have p := word_packing a c w h d y hw (min_le_left w x) low fw (fits H)
  rw [show a+c=b by unfold c; omega] at p
  exact p

end PalletLoading.Balanced
