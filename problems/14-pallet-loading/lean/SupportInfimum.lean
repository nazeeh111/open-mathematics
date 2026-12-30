import SupportCover

/-! On the 39 by 15 instance the infimum of unrounded common modular
bounds over equivalent instances is 86/3. It is never attained. A
primitive sequence realizes the sharp integral margin above 86/3.
All lengths and the modulus are integers after clearing denominators. -/

namespace PalletLoading.Support.ThirtyNine
open AxisChange Lines Paper

variable {X Y u v m r s : ℕ}

private theorem near (h : m∣r+s) (ne : r%m≠0) : m-r%m≤s := by
  have e := Nat.mod_add_mod_eq (a:=r) (b:=s) (c:=m)
  rw [Nat.mod_eq_zero_of_dvd h] at e
  have := Nat.mod_le s m
  split at e <;> omega

/-- Cutting the walls to 6u+3v and 3v leaves the same distance
4u-3v to the upper corner (10u,4u). -/
private theorem distance (d : m∣u ∨ m∣v) (short : 3*v≤4*u) :
    bar (6*u+3*v) (3*v) m ≤ (4*u-3*v)*(4*u-3*v) := by
  unfold bar
  rcases d with d|d
  · by_cases x : (6*u+3*v)%m=0
    · rw [x,zero_mul]
      omega
    by_cases y : (3*v)%m=0
    · rw [y,mul_zero]
      omega
    have i : m∣6*u+3*v+(4*u-3*v) := by
      rw [show 6*u+3*v+(4*u-3*v)=10*u by omega]
      exact dvd_mul_of_dvd_right d _
    have j : m∣3*v+(4*u-3*v) := by
      rw [Nat.add_sub_of_le short]
      exact dvd_mul_of_dvd_right d _
    exact (min_le_right _ _).trans (Nat.mul_le_mul (near i x) (near j y))
  · rw [Nat.mod_eq_zero_of_dvd (show m∣3*v from dvd_mul_of_dvd_right d _),mul_zero]
    omega

/-- The strict rejected sum 8v contributes an integral gap of at
least one in 5v−6u. This strengthens the unrounded comparison. -/
theorem margin (hm : 0<m) (d : m∣u ∨ m∣v)
    (e : SameProfiles 39 15 4 5 X Y u v) :
    86*(u*v)+8*u+3*bar X Y m ≤ 3*(X*Y) := by
  have x : 6*u+3*v≤X := (e.1 6 3).mp (by decide)
  have y : 3*v≤Y := by simpa using (e.2 0 3).mp (by decide)
  have long : ¬0*u+8*v≤X := fun h => absurd ((e.1 0 8).mpr h) (by decide)
  have short : ¬4*u+0*v≤Y := fun h => absurd ((e.2 4 0).mpr h) (by decide)
  let gap := 4*u-3*v
  have eq : gap+3*v=4*u := by unfold gap; omega
  have bal : (6*u+3*v)*(3*v)+16*(u*u)=42*(u*v)+gap*gap := by
    calc
      _ = (6*u+3*v)*(3*v)+(gap+3*v)*(gap+3*v) := by rw [eq]; ring
      _ = (6*u)*(3*v)+2*(3*v)*(gap+3*v)+gap*gap := by ring
      _ = _ := by rw [eq]; ring
  have loss : bar (6*u+3*v) (3*v) m ≤ gap*gap := distance d (by omega)
  have bound : 6*(u*u)+u ≤ 5*(u*v) := by
    calc
      _ = u*(6*u+1) := by ring
      _ ≤ u*(5*v) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have nonneg : bar (6*u+3*v) (3*v) m ≤ (6*u+3*v)*(3*v) :=
    (min_le_left _ _).trans (Nat.mul_le_mul (Nat.mod_le _ _) (Nat.mod_le _ _))
  have bigger := enlarge hm x y (Nat.sub_add_cancel nonneg).le
  omega

private theorem profile (W L : ℕ) (f : FitsInto W 4 5 L 5 6)
    (g : FitsInto (L-1) 5 6 W 4 5) (k i j : ℕ) :
    i*4+j*5≤W ↔ i*(4+5*k)+j*(5+6*k)≤W+L*k := by
  rw [show i*(4+5*k)+j*(5+6*k)=i*4+j*5+(i*5+j*6)*k by ring]
  constructor
  · intro h
    exact Nat.add_le_add h (Nat.mul_le_mul_right _ (f i j h))
  · intro h
    by_contra bad
    have q : L≤i*5+j*6 := by
      by_contra low
      exact bad (g i j (by omega))
    have := Nat.mul_le_mul_right k q
    omega

/-- The zeroth member is the input and the next is 87 by 33 with
sides 9 and 11. All later members preserve both fitting profiles. -/
theorem family (k : ℕ) :
    SameProfiles 39 15 4 5 (39+48*k) (15+18*k) (4+5*k) (5+6*k) := by
  refine ⟨profile 39 48 ?_ ?_ k,profile 15 18 ?_ ?_ k⟩ <;>
    apply (wall_le_iff (by decide) (by decide)).mp <;> decide

theorem coprime (k : ℕ) : Nat.Coprime (4+5*k) (5+6*k) := by
  let u := 4+5*k
  let v := 5+6*k
  have a : Nat.gcd u v∣5*v := dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) _
  have b : Nat.gcd u v∣6*u := dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) _
  have c := Nat.dvd_sub a b
  rw [show 5*v-6*u=1 by unfold u v; omega] at c
  exact Nat.dvd_one.mp c

/-- The corner estimate and the integer margin are exact on the
whole sequence. The excess of the quotient over 86/3 is 8/(3v). -/
theorem sharp (k : ℕ) :
    let u := 4+5*k
    let v := 5+6*k
    let X := 39+48*k
    let Y := 15+18*k
    86*(u*v)+8*u+3*bar X Y u = 3*(X*Y) := by
  intro u v X Y
  have x : X%u=3+3*k := by
    rw [show X=u*9+(3+3*k) by unfold X u; ring,Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by unfold u; omega)
  have y : Y%u=3+3*k := by
    rw [show Y=u*3+(3+3*k) by unfold Y u; ring,Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by unfold u; omega)
  have near : 1+2*k≤3+3*k := by omega
  rw [bar,x,y,show u-(3+3*k)=1+2*k by unfold u; omega,
    min_eq_right (Nat.mul_le_mul near near)]
  unfold X Y u v
  ring

/-- Positive integral data describe every rational common change
after a common scaling. Both forward and reverse implications are
required in the definition of SameProfiles. -/
def bounds : Set ℝ := {q | ∃ X Y u v m : ℕ, 0<u ∧ 0<v ∧ 0<m ∧ (m∣u ∨ m∣v) ∧
  SameProfiles 39 15 4 5 X Y u v ∧
  q=(((X*Y:ℕ):ℝ)-(bar X Y m:ℝ))/((u*v:ℕ):ℝ)}

theorem strict {q : ℝ} (h : q ∈ bounds) : (86:ℝ)/3 < q := by
  obtain ⟨X,Y,u,v,m,hu,hv,hm,d,e,rfl⟩ := h
  have positive : (0:ℝ)<((u*v:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hu hv
  have pos : (0:ℝ)<u := by exact_mod_cast hu
  have g : (86:ℝ)*((u*v:ℕ):ℝ)+8*u+3*(bar X Y m:ℝ) ≤ 3*((X*Y:ℕ):ℝ) := by
    exact_mod_cast margin hm d e
  rw [lt_div_iff₀ positive]
  linarith only [g,pos]

private theorem approach {ε : ℝ} (hε : 0<ε) :
    ∃ q ∈ bounds, q < (86:ℝ)/3+ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (8/ε)
  let u := 4+5*k
  let v := 5+6*k
  let X := 39+48*k
  let Y := 15+18*k
  have hu : 0<u := by unfold u; omega
  have hv : 0<v := by unfold v; omega
  refine ⟨_,⟨X,Y,u,v,u,hu,hv,hu,Or.inl dvd_rfl,family k,rfl⟩,?_⟩
  have positive : (0:ℝ)<((u*v:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hu hv
  have pos : (0:ℝ)<u := by exact_mod_cast hu
  have eq : (86:ℝ)*((u*v:ℕ):ℝ)+8*u+3*(bar X Y u:ℝ) = 3*((X*Y:ℕ):ℝ) := by
    have sh : 86*(u*v)+8*u+3*bar X Y u=3*(X*Y) := sharp k
    exact_mod_cast sh
  have step : (k:ℝ) ≤ 3*(v:ℝ) := by
    exact_mod_cast (show k≤3*v by unfold v; omega)
  have big := ((div_lt_iff₀ hε).mp hk).trans_le (mul_le_mul_of_nonneg_right step hε.le)
  have gain := mul_lt_mul_of_pos_left big pos
  rw [div_lt_iff₀ positive,Nat.cast_mul u v]
  rw [Nat.cast_mul u v] at eq
  linarith only [gain,eq]

theorem infimum : IsGLB bounds ((86:ℝ)/3) ∧ (86:ℝ)/3 ∉ bounds := by
  refine ⟨⟨fun _ h => (strict h).le,?_⟩,fun h => (lt_irrefl _) (strict h)⟩
  intro y hy
  by_contra bad
  obtain ⟨q,hq,small⟩ := approach (sub_pos.mpr (lt_of_not_ge bad))
  have lower : y≤q := hy hq
  linarith only [lower,small]

#print axioms margin
#print axioms family
#print axioms coprime
#print axioms sharp
#print axioms strict
#print axioms infimum
end PalletLoading.Support.ThirtyNine
