import Short

/-!
Distance between two sign words and the vector inequality used at length 111.
The finite exclusions for the short projections are inputs to the distance
implication. They are not part of the formal claim.
-/
namespace Legendre.Distance
open Finset Short
set_option maxHeartbeats 2000000

abbrev I := ZMod 333

def dist (a b : I → ℤ) : ℤ := ∑ i, if a i = b i then (0:ℤ) else 1

theorem differences {a b : I → ℤ} (H : IsPair a b) :
    mass (fun i => a i - b i) = 2 * dist a b := by
  unfold mass dist
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rcases H.1 i with ⟨ha,hb⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> norm_num [ha,hb]

theorem agreements {a b : I → ℤ} (H : IsPair a b) :
    mass (fun i => a i + b i) = 2 * (333 - dist a b) := by
  have h : mass (fun i => a i + b i) + 2 * dist a b = ∑ _ : I, (2:ℤ) := by
    unfold mass dist
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases H.1 i with ⟨ha,hb⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> norm_num [ha,hb]
  have k : (∑ _ : I, (2:ℤ)) = 666 := by simp [I,ZMod.card]
  omega

theorem score {a b : I → ℤ} (H : IsPair a b) :
    (∑ i, a i * b i) = 333 - 2 * dist a b := by
  have h : (∑ i, a i * b i) + 2 * dist a b = ∑ _ : I, (1:ℤ) := by
    unfold dist
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases H.1 i with ⟨ha,hb⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> norm_num [ha,hb]
  have k : (∑ _ : I, (1:ℤ)) = 333 := by simp [I,ZMod.card]
  omega

variable {G D : Type} [AddCommGroup G] [Fintype G] [AddCommGroup D]
    [Fintype D] [DecidableEq D]

theorem contraction (π : G →+ D) (u : G → ℤ) :
    mass (project π u) ≤ mass u := by
  calc
    _ ≤ ∑ j, project π (fun i => |u i|) j := by
      apply sum_le_sum
      intro j _
      unfold project
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum fun i _ => by split <;> simp
    _ = _ := project_sum π (fun i => |u i|)

theorem interval {a b : I → ℤ} (H : IsPair a b) (π : I →+ D)
    (hd : 24 ≤ mass (fun i => project π a i - project π b i))
    (hs : 22 ≤ mass (fun i => project π a i + project π b i)) :
    12 ≤ dist a b ∧ dist a b ≤ 322 ∧
    -311 ≤ ∑ i, a i * b i ∧ (∑ i, a i * b i) ≤ 309 := by
  have sub : project π (fun i => a i - b i) =
      fun j => project π a j - project π b j := by
    funext j
    unfold project
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by split <;> simp
  have add : project π (fun i => a i + b i) =
      fun j => project π a j + project π b j := funext (proj_add π a b)
  have d := contraction π (fun i => a i - b i)
  have s := contraction π (fun i => a i + b i)
  rw [sub, differences H] at d
  rw [add, agreements H] at s
  rw [score H]
  omega

variable [DecidableEq G]

theorem estimate (x y v : G → ℤ) (m : ℤ)
    (rule : ∀ s, corr x s + corr y s = (if s = 0 then 334 else 0) - m)
    (zero : ∑ i, v i = 0) :
    (334 - mass x ^ 2) * energy v ≤ energy (conv y v) := by
  have t := Short.identity x y v m rule zero
  have r := Short.bound x v
  linarith

theorem nine (x y v : G → ℤ) (m : ℤ)
    (rule : ∀ s, corr x s + corr y s = (if s = 0 then 334 else 0) - m)
    (zero : ∑ i, v i = 0) (small : mass x ≤ 9) :
    253 * weight v ≤ energy (conv y v) := by
  have u : 0 ≤ mass x := sum_nonneg fun _ _ => abs_nonneg _
  have e : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _
  have z : 253 ≤ 334 - mass x ^ 2 := by nlinarith
  exact (mul_le_mul_of_nonneg_left (weight_le v) (by decide : (0:ℤ) ≤ 253)).trans
    ((mul_le_mul_of_nonneg_right z e).trans (estimate x y v m rule zero))

theorem exclusion {a b : I → ℤ} (H : IsPair a b) (π : I →+ G)
    (fib : ∀ s, (univ.filter fun i => π i = s).card = 3)
    (x y v : G → ℤ) (left : ∀ i, project π a i = x i + y i)
    (right : ∀ i, project π b i = x i - y i)
    (zero : ∑ i, v i = 0) (small : mass x ≤ 9)
    (heavy : 68 ≤ weight v) (short : energy (conv y v) ≤ 8928) : False := by
  have h := nine x y v 3 (half_rule H π 3 fib x y left right) zero small
  omega

theorem eight (x y v : G → ℤ) (m : ℤ)
    (rule : ∀ s, corr x s + corr y s = (if s = 0 then 334 else 0) - m)
    (zero : ∑ i, v i = 0) (small : mass x ≤ 8)
    (short : energy (conv y v) < 1080) :
    energy v ≤ 3 := by
  have u : 0 ≤ mass x := sum_nonneg fun _ _ => abs_nonneg _
  have e : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _
  have z : 270 ≤ 334 - mass x ^ 2 := by nlinarith
  have h := (mul_le_mul_of_nonneg_right z e).trans (estimate x y v m rule zero)
  omega

omit [AddCommGroup G] in
private theorem spike (u : G → ℤ) (nonneg : ∀ i, 0 ≤ u i)
    (one : ∑ i, u i = 1) :
    ∃ a, ∀ i, u i = if i = a then 1 else 0 := by
  have exists_pos : ∃ i, 0 < u i := by
    by_contra! h
    have t : ∑ i, u i ≤ 0 := sum_nonpos fun i _ => h i
    omega
  obtain ⟨a,ha⟩ := exists_pos
  let r := fun i => u i - if i = a then 1 else 0
  have nn : ∀ i, 0 ≤ r i := by
    intro i
    by_cases hi : i = a
    · subst i
      simp only [r, if_true]
      omega
    · simpa [r,hi] using nonneg i
  have z : ∑ i, r i = 0 := by simp [r,sum_sub_distrib,one]
  have zr := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp z
  exact ⟨a,fun i => sub_eq_zero.mp (zr i (mem_univ i))⟩

omit [AddCommGroup G] in
theorem two_sites (v : G → ℤ) (zero : ∑ i, v i = 0)
    (nz : v ≠ 0) (short : energy v ≤ 3) :
    ∃ a b : G, a ≠ b ∧
      ∀ i, v i = (if i=a then 1 else 0) - (if i=b then 1 else 0) := by
  let p := fun i => max (v i) 0
  let n := fun i => max (-(v i)) 0
  have split : ∀ i, v i = p i - n i := by
    intro i
    unfold p n
    omega
  have ps : ∀ i, 0 ≤ p i := fun i => le_max_right _ _
  have ns : ∀ i, 0 ≤ n i := fun i => le_max_right _ _
  have same : ∑ i, p i = ∑ i, n i := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    exact (sum_congr rfl fun i _ => (split i).symm).trans zero
  have lim : (∑ i, p i) + (∑ i, n i) ≤ energy v := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h : 0 ≤ v i ^ 2 := sq_nonneg _
    have a : v i ≤ v i ^ 2 := by
      by_cases e : v i ≤ 0
      · omega
      · have : 1 ≤ v i := by omega
        nlinarith
    have b : -v i ≤ v i ^ 2 := by
      by_cases e : 0 ≤ v i
      · omega
      · have : 1 ≤ -v i := by omega
        nlinarith
    unfold p n
    omega
  have one : ∑ i, p i = 1 := by
    have lower : 0 ≤ ∑ i, p i := sum_nonneg fun i _ => ps i
    by_contra no
    have d : ∑ i, p i = 0 := by omega
    have e : ∑ i, n i = 0 := by omega
    have f := (sum_eq_zero_iff_of_nonneg (fun i _ => ps i)).mp d
    have g := (sum_eq_zero_iff_of_nonneg (fun i _ => ns i)).mp e
    apply nz
    funext i
    change v i = 0
    rw [split i, f i (mem_univ i), g i (mem_univ i), sub_zero]
  obtain ⟨a,ha⟩ := spike p ps one
  obtain ⟨b,hb⟩ := spike n ns (same.symm.trans one)
  have final : ∀ i, v i = (if i=a then 1 else 0) - (if i=b then 1 else 0) :=
    fun i => (split i).trans (by rw [ha,hb])
  refine ⟨a,b,?_,final⟩
  intro eq
  apply nz
  funext i
  simp [final i,eq]

theorem recovery (x y v : G → ℤ) (m : ℤ)
    (rule : ∀ s, corr x s + corr y s = (if s = 0 then 334 else 0) - m)
    (zero : ∑ i, v i = 0) (nz : v ≠ 0) (small : mass x ≤ 8)
    (short : energy (conv y v) < 1080) :
    ∃ a b : G, a ≠ b ∧ ∀ i, conv y v i = y (i-a) - y (i-b) := by
  obtain ⟨a,b,ne,h⟩ := two_sites v zero nz (eight x y v m rule zero small short)
  refine ⟨a,b,ne,?_⟩
  intro i
  rw [exchange y v]
  simp [conv, h, sub_mul, ite_mul, sum_sub_distrib]

end Legendre.Distance
