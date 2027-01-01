import Completion

/-! A test for a pair of odd integer words. It combines correlations
of increments at step 37 with correlations of column sums. No bounds
on the integer entries are used as input. -/
namespace Legendre.Step

open Finset
abbrev C := ZMod 333

def target (s : C) : ℤ := (if s = 0 then 668 else 0) + (-2)
def step (x : C → ℤ) (i : C) := x i - x (i+37)
def lap (f : C → ℤ) (i : C) := 2 * f i - f (i+37) - f (i-37)

theorem difference (x : C → ℤ) (s : C) :
    corr (step x) s = lap (corr x) s := by
  have a : (∑ i, x (i+37) * x (i+s+37)) = corr x s := by
    simpa [corr, add_assoc, add_comm, add_left_comm] using
      (Equiv.sum_comp (Equiv.addRight (37:C)) (fun i => x i * x (i+s)))
  have b : (∑ i, x (i+37) * x (i+s)) = corr x (s-37) := by
    have q (i : C) : i+37+(s-37) = i+s := by simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
    simpa [corr, q] using
      (Equiv.sum_comp (Equiv.addRight (37:C)) (fun i => x i * x (i+(s-37))))
  calc
    _ = (∑ i, x i * x (i+s)) + (∑ i, x (i+37) * x (i+s+37)) -
          (∑ i, x i * x (i+(s+37))) - ∑ i, x (i+37) * x (i+s) := by
      rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      simp only [step, add_assoc]
      ring
    _ = _ := by rw [a,b]; unfold lap corr; ring

theorem along (f : C → ℤ) (h : ∀ i, lap f i = 0) (s : C) :
    f (s+37) = f s := by
  have r (k : ℕ) : f (s+k • (37:C)) = f s + (k:ℤ)*(f (s+37)-f s) := by
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k u v =>
      have b := h (s+(k+1) • (37:C))
      unfold lap at b
      rw [show s+(k+1) • (37:C)+37=s+(k+2) • (37:C) by
            rw [show k+2=k+1+1 by omega, add_smul (k+1),one_smul,add_assoc],
          show s+(k+1) • (37:C)-37=s+k • (37:C) by
            rw [add_smul,one_smul,← add_assoc,add_sub_cancel_right],u,v] at b
      push_cast at b ⊢
      linarith
  have t := r 9
  rw [show (9:ℕ) • (37:C) = 0 by decide,add_zero] at t
  norm_num at t
  omega

theorem same_column (f : C → ℤ) (h : ∀ i, lap f i = 0)
    {s t : C} (e : p37 t = p37 s) : f t = f s := by
  have v : ((t-s).val : ZMod 37) = 0 := by
    have g : p37 (t-s) = 0 := by rw [map_sub,e,sub_self]
    rw [← ZMod.natCast_zmod_val (t-s)] at g
    simpa [p37] using g
  have dvd : 37 ∣ (t-s).val := by
    apply Nat.dvd_of_mod_eq_zero
    simpa only [ZMod.val_natCast, ZMod.val_zero] using congrArg ZMod.val v
  obtain ⟨k,hk⟩ := dvd
  have equal : t = s + k • (37:C) := by
    have w := ZMod.natCast_zmod_val (t-s)
    rw [hk,Nat.cast_mul,Nat.cast_ofNat,mul_comm] at w
    rw [nsmul_eq_mul,w]
    simp [sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
  have b (j : ℕ) : f (s+j • (37:C)) = f s := by
    induction j with
    | zero => simp
    | succ j ih => rw [succ_nsmul,← add_assoc,along f h,ih]
  rw [equal]
  exact b k

theorem zero (f : C → ℤ) (h : ∀ i, lap f i = 0)
    (v : ∀ r, project p37 f r = 0) (s : C) : f s = 0 := by
  let A := univ.filter fun i => p37 i = p37 s
  have x : A.card = 9 := fibers p37 onto37 9 (by simp [ZMod.card]) (p37 s)
  have y : (∑ i ∈ A, f i) = 0 := by simpa only [project,← sum_filter] using v (p37 s)
  have u : (∑ i ∈ A, f i) = ∑ _i ∈ A, f s :=
    sum_congr rfl fun _ hi => same_column f h (mem_filter.mp hi).2
  rw [u,sum_const,x,nsmul_eq_mul] at y
  norm_num at y
  omega

theorem signs (a b : C → ℤ) (e : corr a 0 + corr b 0 = 666)
    (h : ∀ i, a i ≠ 0 ∧ b i ≠ 0) :
    ∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1) := by
  have square {x : ℤ} (hx : x ≠ 0) : 1 ≤ x*x := by
    have z : 0 < x*x := by simpa only [sq] using sq_pos_of_ne_zero hx
    omega
  have total : ∑ i, (a i*a i + b i*b i - 2) = 0 := by
    simp only [corr,add_zero] at e
    rw [sum_sub_distrib,sum_add_distrib,e]
    simp [ZMod.card]
  have all : ∀ i ∈ (univ : Finset C), a i*a i + b i*b i - 2 = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun i _ => by
      have u := square (h i).1
      have v := square (h i).2
      linarith)).mp total
  have unit {x : ℤ} (r : x*x=1) : x=1 ∨ x= -1 := by
    have w : (x-1)*(x+1)=0 := by nlinarith
    rcases mul_eq_zero.mp w with v|v <;> omega
  intro i
  have u := all i (mem_univ _)
  have v := square (h i).1
  have w := square (h i).2
  constructor <;> apply unit <;> linarith

/-- The increment and margin conditions suffice, including at lag zero. -/
theorem criterion (a b : C → ℤ) (sa : ∑ i, a i = 1) (sb : ∑ i, b i = 1)
    (nz : ∀ i, a i ≠ 0 ∧ b i ≠ 0) :
    IsPair a b ↔
      (∀ s, corr (step a) s + corr (step b) s = lap target s) ∧
      ∀ r, corr (project p37 a) r + corr (project p37 b) r =
        (if r = 0 then 668 else 0) - 18 := by
  have target_project (r : ZMod 37) :
      project p37 target r = (if r=0 then 668 else 0) - 18 := by
    have fib := fibers p37 onto37 9 (by simp [ZMod.card])
    change project p37 (fun i => (if i=0 then 668 else 0) + (-2)) r = _
    rw [proj_add]
    simp [project, ← sum_filter, fib, eq_comm (a := (0:ZMod 37)), sub_eq_add_neg]
  constructor
  · intro h
    constructor
    · intro s
      rw [difference,difference]
      have same : ∀ t, corr a t + corr b t = target t := pair_corr h
      unfold lap
      linarith [same s,same (s+37),same (s-37)]
    · intro r
      simpa using compression h p37 9 (fibers p37 onto37 9 (by simp [ZMod.card])) r
  · rintro ⟨t,r⟩
    let f := fun s => corr a s + corr b s - target s
    have z : ∀ s, f s = 0 := by
      apply zero
      · intro s
        have u := t s
        rw [difference,difference] at u
        unfold lap at u
        unfold lap f
        linarith
      · intro j
        have v := r j
        rw [project_corr,project_corr,← proj_add,← target_project] at v
        have add : (fun s => f s + target s) = (fun s => corr a s + corr b s) := by
          funext i; simp [f]
        have w := congrArg (fun u => project p37 u j) add
        change project p37 (fun i => f i + target i) j = project p37 (fun i => corr a i + corr b i) j at w
        rw [proj_add,v] at w
        linarith
    have u : ∀ s, corr a s + corr b s = target s := fun s => sub_eq_zero.mp (z s)
    refine ⟨signs a b (by simpa [target] using u 0) nz,sa,sb,?_⟩
    intro s hs
    simpa [target,hs] using u s

end Legendre.Step
