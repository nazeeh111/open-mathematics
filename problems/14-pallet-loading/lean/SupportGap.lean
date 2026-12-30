import SupportUnits

/-! A limitation of the test on a 24 by 22 board with 3 by 5 tiles.
A split into 20 of width 5 and 15 of width 3 survives every modular
area comparison, even when the two axes are changed independently. -/

namespace PalletLoading.Support.Gap
open AxisChange Lines

variable {m X Y p q t : ℕ}

private theorem pass (loss : bar X Y m ≤ t)
    {T : ℕ} (balance : X*Y+p*q*m*m=(q*X+p*Y)*m+t)
    (enough : T+p*q*m ≤ q*X+p*Y) : T*m+bar X Y m ≤ X*Y := by
  have cost := Nat.mul_le_mul_right m enough
  rw [add_mul] at cost
  omega

/-- The integer corner (p,q) lies below both normalized wall lengths. -/
private theorem low (x : p*m≤X) (y : q*m≤Y)
    {T : ℕ} (h : T+p*q*m ≤ q*X+p*Y) : T*m+bar X Y m ≤ X*Y := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le x
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le y
  apply pass (t:=r*s) _ (by ring) h
  unfold bar
  refine (min_le_left _ _).trans ?_
  rw [mul_comm p m,mul_comm q m,Nat.mul_add_mod,Nat.mul_add_mod]
  exact Nat.mul_le_mul (Nat.mod_le _ _) (Nat.mod_le _ _)

private theorem distance (x : X≤p*m) (ne : X%m≠0) : m-X%m≤p*m-X := by
  have e := Nat.mod_add_mod_eq (a:=X) (b:=p*m-X) (c:=m)
  rw [Nat.add_sub_of_le x,Nat.mul_mod_left] at e
  have := Nat.mod_le (p*m-X) m
  split at e <;> omega

/-- The integer corner (p,q) lies above both normalized wall lengths. -/
private theorem high (x : X≤p*m) (y : Y≤q*m)
    {T : ℕ} (h : T+p*q*m ≤ q*X+p*Y) : T*m+bar X Y m ≤ X*Y := by
  have loss : bar X Y m ≤ (p*m-X)*(q*m-Y) := by
    unfold bar
    by_cases f : X%m=0
    · rw [f,zero_mul]
      omega
    by_cases g : Y%m=0
    · rw [g,mul_zero]
      omega
    exact (min_le_right _ _).trans (Nat.mul_le_mul (distance x f) (distance y g))
  apply pass loss _ h
  calc
    _ = X*Y+(X+(p*m-X))*(Y+(q*m-Y)) := by rw [Nat.add_sub_of_le x,Nat.add_sub_of_le y]; ring
    _ = (Y+(q*m-Y))*X+(X+(p*m-X))*Y+(p*m-X)*(q*m-Y) := by ring
    _ = _ := by rw [Nat.add_sub_of_le x,Nat.add_sub_of_le y]; ring

private theorem base_three : UnitTests 24 22 3 5 20 15 := by
  intro m z w _
  let X := wall 24 3 5 m z
  let Y := wall 22 3 5 m w
  have a : FitsInto 24 3 5 X m z := (wall_le_iff (by decide) (by decide)).mp le_rfl
  have b : FitsInto 22 3 5 Y m w := (wall_le_iff (by decide) (by decide)).mp le_rfl
  have x : 8*m≤X := by simpa using a 8 0 (by decide)
  have y : 7*m≤Y := by simpa using b 7 0 (by decide)
  have f := a 3 3 (by decide)
  have g := b 4 2 (by decide)
  rw [show 20*(z*m)+15*(m*w)=(20*z+15*w)*m by ring]
  exact low x y (by omega)

private theorem base_five : UnitTests 24 22 5 3 15 20 := by
  intro m z w _
  let X := wall 24 5 3 m z
  let Y := wall 22 5 3 m w
  have a : FitsInto 24 5 3 X m z := (wall_le_iff (by decide) (by decide)).mp le_rfl
  have b : FitsInto 22 5 3 Y m w := (wall_le_iff (by decide) (by decide)).mp le_rfl
  have x : 4*m≤X := by simpa using a 4 0 (by decide)
  have y : 4*m≤Y := by simpa using b 4 0 (by decide)
  have z8 : 8*z≤X := by simpa using a 0 8 (by decide)
  have w7 : 7*w≤Y := by simpa using b 0 7 (by decide)
  have f := a 3 3 (by decide)
  have g := b 2 4 (by decide)
  rw [show 15*(z*m)+20*(m*w)=(15*z+20*w)*m by ring]
  rcases le_total (5*m) X with large|small
  · exact low large y (by omega)
  rcases le_total (5*m) Y with tall|short
  · exact low x tall (by omega)
  · exact high small short (by omega)

/-- The two orientation counts meet every inequality simultaneously. -/
theorem admitted : Compatible 24 22 3 5 20 15 :=
  (units_iff (by decide) (by decide)).mpr ⟨base_three,base_five⟩

/-- There is no freedom to choose a different split for 35. -/
theorem only_split {k l : ℕ} (t : k+l=35) (h : Compatible 24 22 3 5 k l) :
    k=20 ∧ l=15 := by
  have narrow (p : Probe) (valid : p.Valid) :
      (p.span 24 22 3 5 35).1 ≤ k ∧ k ≤ (p.span 24 22 3 5 35).2 := by
    apply p.span_iff.mpr
    rw [show 35-k=l by omega]
    exact ⟨by omega,(compatible_iff (by decide) (by decide)).mp h p valid⟩
  have f := narrow ⟨12,20,11,20,20⟩ (by decide)
  have g := narrow ⟨3,6,4,6,6⟩ (by decide)
  rw [show Probe.span ⟨12,20,11,20,20⟩ 24 22 3 5 35=(20,35) by decide] at f
  rw [show Probe.span ⟨3,6,4,6,6⟩ 24 22 3 5 35=(0,20) by decide] at g
  omega

theorem no_certificate : ¬∃ p q, verify 24 22 3 5 35 p q=true :=
  fun h => (verify_iff (by decide) (by decide)).mp h ⟨20,15,rfl,admitted⟩

#print axioms admitted
#print axioms only_split
#print axioms no_certificate
end PalletLoading.Support.Gap
