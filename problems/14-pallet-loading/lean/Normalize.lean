import Acceptance

/-! The real-coordinate packing problem on the original input is equivalent
to its instance after division by any common factor of the tile sides.
The pallet sides need not be divisible. -/

namespace PalletLoading

variable {W H a b n g : ℕ}

private def NatPacks (W H a b n : ℕ) : Prop :=
  ∃ w h x y : Fin n → ℕ,
    (∀ i, (w i = a ∧ h i = b) ∨ (w i = b ∧ h i = a)) ∧
    (∀ i, x i + w i ≤ W ∧ y i + h i ≤ H) ∧
    ∀ i j, i ≠ j → x i + w i ≤ x j ∨ x j + w j ≤ x i ∨
      y i + h i ≤ y j ∨ y j + h j ≤ y i

private theorem real_iff_nat :
    RealPacks W H a b n ↔ NatPacks W H a b n := by
  constructor
  · rintro ⟨w,h,d,hfit⟩
    obtain ⟨x,y,fit⟩ := (real_packing_iff_integer _ _ w h).mp hfit
    change (∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ x i + w i ≤ (W : ℤ) ∧ y i + h i ≤ (H : ℤ)) ∧
      (∀ i j, i ≠ j → x i + w i ≤ x j ∨ x j + w j ≤ x i ∨
        y i + h i ≤ y j ∨ y j + h j ≤ y i) at fit
    refine ⟨fun i => (w i).toNat, fun i => (h i).toNat, fun i => (x i).toNat,
      fun i => (y i).toNat, ?_, ?_, ?_⟩
    · intro i
      have := d i
      dsimp only
      omega
    · intro i
      have := d i
      have := fit.1 i
      dsimp only
      omega
    · intro i j hne
      have di := d i
      have dj := d j
      have hi := fit.1 i
      have hj := fit.1 j
      have := fit.2 i j hne
      dsimp only
      omega
  · rintro ⟨w,h,x,y,d,f,s⟩
    refine ⟨fun i => (w i : ℤ), fun i => (h i : ℤ), ?_,
      (real_packing_iff_integer _ _ _ _).mpr ?_⟩
    · intro i
      have := d i
      dsimp only
      omega
    refine ⟨fun i => (x i : ℤ), fun i => (y i : ℤ), ?_⟩
    change (∀ i, (0 : ℤ) ≤ x i ∧ (0 : ℤ) ≤ y i ∧ (x i : ℤ) + w i ≤ W ∧
      (y i : ℤ) + h i ≤ H) ∧
      (∀ i j, i ≠ j → (x i : ℤ) + w i ≤ x j ∨ (x j : ℤ) + w j ≤ x i ∨
        (y i : ℤ) + h i ≤ y j ∨ (y j : ℤ) + h j ≤ y i)
    constructor
    · intro i
      have := f i
      omega
    · intro i j hne
      have := s i j hne
      omega

theorem normalize_factor (gp : 0 < g) (da : g ∣ a) (db : g ∣ b) :
    RealPacks W H a b n ↔ RealPacks (W/g) (H/g) (a/g) (b/g) n := by
  rw [real_iff_nat, real_iff_nat]
  constructor
  · rintro ⟨w,h,x,y,d,f,s⟩
    have project {u v c : ℕ} (hc : g ∣ c) (h : u + c ≤ v) :
        u/g + c/g ≤ v/g := by
      rw [← Nat.add_mul_div_left u (c/g) gp, Nat.mul_div_cancel' hc]
      exact Nat.div_le_div_right h
    have divs (i) : g ∣ w i ∧ g ∣ h i := by
      rcases d i with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> rw [hi,hj] <;> exact ⟨by assumption,by assumption⟩
    refine ⟨fun i => w i/g,fun i => h i/g,fun i => x i/g,fun i => y i/g,?_,?_,?_⟩
    · intro i
      rcases d i with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> simp [hi,hj]
    · intro i
      exact ⟨project (divs i).1 (f i).1, project (divs i).2 (f i).2⟩
    · intro i j ne
      exact (s i j ne).imp (project (divs i).1)
        (Or.imp (project (divs j).1) (Or.imp (project (divs i).2) (project (divs j).2)))
  · rintro ⟨w,h,x,y,d,f,s⟩
    have liftStep {u c v : ℕ} (le : u+c ≤ v) :
        u*g + c*g ≤ v*g := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ le
    refine ⟨fun i => w i*g,fun i => h i*g,fun i => x i*g,fun i => y i*g,?_,?_,?_⟩
    · intro i
      rcases d i with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;>
        simp only [hi,hj,Nat.div_mul_cancel da,Nat.div_mul_cancel db] <;> simp
    · intro i
      exact ⟨(liftStep (f i).1).trans (Nat.div_mul_le_self W g),
        (liftStep (f i).2).trans (Nat.div_mul_le_self H g)⟩
    · intro i j ne
      exact (s i j ne).imp liftStep (Or.imp liftStep (Or.imp liftStep liftStep))

theorem normalize_gcd (ha : 0<a) :
    RealPacks W H a b n ↔ RealPacks (W/a.gcd b) (H/a.gcd b) (a/a.gcd b) (b/a.gcd b) n :=
  normalize_factor (Nat.gcd_pos_of_pos_left b ha) (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

namespace Acceptance

/-- Full small-waste decision equivalence on the five original integers.
Only the arithmetic promise and the layout parameters are normalized. -/
theorem original_array (A B a b n k : ℕ) (ha : 0<a) (hn : 0<n)
    (hp : (let g := a.gcd b
           let u := a/g
           let v := b/g
           u ≠ v ∧ Lines.AtMostOne u v (B/g) ∧ Lines.AtMostOne u v (A/g) ∧
           (A/g)*(B/g)=n*(u*v)+k ∧ 0<k ∧ k<u ∧ k<v)) :
    RealPacks A B a b n ↔
      (let g := a.gcd b
       layouts (A/g) (B/g) (a/g) (b/g) k ∨ layouts (A/g) (B/g) (b/g) (a/g) k) := by
  rw [normalize_gcd ha]
  obtain ⟨ne,hu,hv,area,hk,hka,hkb⟩ := hp
  exact Lines.small_iff hn ne hu hv area hk hka hkb

example : RealPacks 11 10 6 4 4 :=
  (normalize_factor (g:=2) (by decide) (by decide) (by decide)).mpr
    (Cyclic.cyclic_real 1 1 1 1 1 1 3 2 1 1 rfl rfl)

#print axioms normalize_gcd
#print axioms original_array

end Acceptance
end PalletLoading
