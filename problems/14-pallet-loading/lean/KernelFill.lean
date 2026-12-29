import KernelGap
import ColumnTracks

/-! An exact filling test, a full-column witness and the case of
zero waste. The test takes the least residue of a coefficient using
a modular inverse, even for boards with exponentially long sides. -/

namespace PalletLoading.Waste
open Finset Lines Grids Regions

variable {a b W H n K : ℕ}

def filling (a b H : ℕ) : Bool :=
  decide (((H:ℤ)*inv b a%b).toNat*a≤H)

theorem filling_iff (hb : 0<b) (cop : a.Coprime b) :
    filling a b H=true ↔ Fill a b H := by
  have pos : 0<(b:ℤ) := by omega
  have det := inverse cop.symm
  let i := ((H:ℤ)*inv b a%b).toNat
  have ie : (i:ℤ)=(H:ℤ)*inv b a%b := Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')
  simp only [filling,decide_eq_true_eq]
  change i*a≤H ↔ _
  constructor
  · intro h
    let j := ((H:ℤ)*inv b a/b)*a-(H:ℤ)*partner b a
    have eq : (H:ℤ)=(i:ℤ)*a+j*b := by
      rw [ie,Int.emod_def]
      unfold j
      have e := congrArg (fun x : ℤ => H*x) det
      dsimp only at e
      linarith only [e]
    have le : (i:ℤ)*a≤H := by exact_mod_cast h
    have jp : 0≤j := nonneg_of_mul_nonneg_left (by omega : 0≤j*b) pos
    refine ⟨i,j.toNat,?_⟩
    apply (Nat.cast_inj (R:=ℤ)).mp
    push_cast
    rw [Int.toNat_of_nonneg jp,← eq]
  · rintro ⟨r,s,e⟩
    have eq : (H:ℤ)*inv b a = r + ((r:ℤ)*partner b a+s*inv b a)*b := by
      rw [e]
      push_cast
      have f := congrArg (fun x : ℤ => r*x) det
      dsimp only at f
      linarith only [f]
    have small : i≤r := by
      rw [eq,Int.add_mul_emod_self_right] at ie
      have z : (r:ℤ)%b≤r := by exact_mod_cast Nat.mod_le r b
      omega
    rw [e]
    exact (Nat.mul_le_mul_right _ small).trans (Nat.le_add_right _ _)

theorem filled (cop : Nat.Coprime a b)
    (area : W*H=n*(a*b)+K) (long : K<W) (fit : RealPacks W H a b n) :
    Fill a b H := by
  by_cases eq : a=b
  · have one := cop.gcd_eq_one
    rw [eq,Nat.gcd_self] at one
    exact ⟨0,H,by simp [one]⟩
  obtain ⟨Z,g⟩ := integer_boxes fit
  have nohole : ∃ x ∈ axis 0 W, x ∉ (missing Z W H).image Prod.fst := by
    by_contra hh
    have sub : axis 0 W ⊆ (missing Z W H).image Prod.fst := by
      intro x hx
      by_contra bad
      exact hh ⟨x,hx,bad⟩
    have bound := (card_le_card sub).trans card_image_le
    rw [axis_card,g.waste area] at bound
    omega
  obtain ⟨x,hx,ho⟩ := nohole
  have hf := g.full hx (fun y _ hxy => ho (mem_image.mpr ⟨(x,y),hxy,rfl⟩))
  have he := hf.symm.trans (g.by_width eq x)
  exact ⟨_,_,by rw [he,mul_comm a,mul_comm b]⟩

theorem transpose (fit : RealPacks W H a b n) : RealPacks H W a b n := by
  obtain ⟨w,t,x,y,d,f,sep⟩ := real_iff_nat.mp fit
  apply real_iff_nat.mpr
  refine ⟨t,w,y,x,?_,fun i => (f i).symm,?_⟩
  · intro i
    rcases d i with t|t
    · exact Or.inr t.symm
    · exact Or.inl t.symm
  · intro i j ne
    have := sep i j ne
    omega

theorem built (ha : 0<a) (hb : 0<b) (area : W*H=n*(a*b)+K)
    (g : Build W H a b K) : RealPacks W H a b n := by
  obtain ⟨k,c⟩ := g
  rw [area,Nat.add_sub_cancel] at c
  exact c.sound ha hb

private theorem divides {m : ℕ} (hm : 0<m) (h : bar W H m≤0) :
    m∣W ∨ m∣H := by
  have x := Nat.mod_lt W hm
  have y := Nat.mod_lt H hm
  have nonzero := Nat.mul_pos (show 0<m-W%m by omega) (show 0<m-H%m by omega)
  unfold bar at h
  rcases Nat.mul_eq_zero.mp (show W%m*(H%m)=0 by omega) with e|e
  · exact Or.inl (Nat.dvd_of_mod_eq_zero e)
  · exact Or.inr (Nat.dvd_of_mod_eq_zero e)

def perfect (W H a b : ℕ) : Bool :=
  filling a b W && filling a b H && decide ((a∣W ∨ a∣H) ∧ (b∣W ∨ b∣H))

/-- Exact arithmetic decision for zero waste, including squares. -/
theorem perfect_iff (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    (wp : 0<W) (hp : 0<H) (area : W*H=n*(a*b)+0) :
    RealPacks W H a b n ↔ perfect W H a b=true := by
  simp only [perfect,Bool.and_eq_true,decide_eq_true_eq,filling_iff hb cop]
  constructor
  · intro h
    exact ⟨⟨filled cop ((mul_comm H W).trans area) hp (transpose h),
      filled cop area wp h⟩,divides ha (bar_lower h area (Or.inl rfl) ha),
      divides hb (bar_lower h area (Or.inr rfl) hb)⟩
  rintro ⟨⟨x,y⟩,(aw|ah),(bw|bh)⟩ <;> apply built ha hb area
  · obtain ⟨t,e⟩ := cop.mul_dvd_of_dvd_of_dvd aw bw
    rw [e,mul_comm (a*b)]
    exact Build.strip y t
  · exact (Build.grid bh aw).turn
  · exact Build.grid bw ah
  · obtain ⟨t,e⟩ := cop.mul_dvd_of_dvd_of_dvd ah bh
    rw [e,mul_comm (a*b)]
    exact (Build.strip x t).turn

#print axioms filling_iff
#print axioms filled
#print axioms built
#print axioms perfect_iff
end PalletLoading.Waste
