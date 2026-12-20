import Direct.FirstLeak

/-! How often can a thinned sample distinguish q rows up to L possibilities each? -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1100000

namespace Product

variable {n q Q j d L : ℕ} {p a : ℚ}

/-- Variables of a constraint system, grouped by row. -/
abbrev Word (q Q : ℕ) := Fin q → Fin Q

variable (X : Finset (Word q Q)) (A : Word q Q → Point n)
    (C : Word q Q → Fin q → Finset (Fin Q))

def rivals (x : Word q Q) (i : Fin q) := X.filter (fun y => y i ∉ C x i)

def pass (x : Word q Q) (i : Fin q) (T : Point n) : Prop :=
  ∀ y ∈ rivals X C x i, ¬ A y ⊆ T

def accept (x : Word q Q) (T : Point n) : Prop :=
  A x ⊆ T ∧ ∀ i, pass X A C x i T

theorem pass_down (x : Word q Q) (i : Fin q) (B : Point n) :
    Down (fun T => pass X A C x i (B ∪ T)) := by
  intro T U h good y hy sub
  exact good y hy (sub.trans (union_subset_union Subset.rfl h))

/-- If x passes, all counted y lie in the product of x's lists. -/
theorem bounded (size : ∀ x ∈ X, ∀ i, (C x i).card ≤ L) (T : Point n) :
    (X.filter (fun x => accept X A C x T)).card ≤ L^q := by
  by_cases yes : (X.filter (fun x => accept X A C x T)).Nonempty
  · obtain ⟨x,hx⟩ := yes
    obtain ⟨inX,_,ok⟩ := mem_filter.mp hx
    have sub : (X.filter (fun x => accept X A C x T)) ⊆ Fintype.piFinset (C x) := by
      intro y hy
      obtain ⟨belongs,holds,_⟩ := mem_filter.mp hy
      apply Fintype.mem_piFinset.mpr
      intro i
      exact Classical.byContradiction (fun miss => ok i y (mem_filter.mpr ⟨belongs,miss⟩) holds)
    apply le_trans (card_le_card sub)
    rw [Fintype.card_piFinset]
    have count : (∏ _ : Fin q, L) = L^q := by simp
    rw [← count]
    exact prod_le_prod (by intros; omega) (fun i _ => size x inX i)
  · rw [not_nonempty_iff_eq_empty.mp yes]
    simp

theorem small_power (lo : 0 ≤ p) (hi : p ≤ 1) {b : ℕ} (len : b ≤ d) : p^d ≤ p^b := by
  have e := pow_le_one₀ lo hi (n := d-b)
  have k := mul_le_mul_of_nonneg_left e (pow_nonneg lo b)
  rwa [←pow_add,Nat.add_sub_of_le len,mul_one] at k

theorem lower (lo : 0 ≤ p) (hi : p ≤ 1) (mass : 1/2 ≤ (1-p)^j)
    (safe : 0 ≤ a) (x : Word q Q) (len : (A x).card ≤ d)
    (all : ∀ i, a ≤ density (A x) (pass X A C x i)) :
    (p^d)^j * a^q ≤ (chance p univ (accept X A C x))^j := by
  let E := fun (i : Fin q) (T : Point n) => pass X A C x i (A x ∪ T)
  have each (i : Fin q) : a ≤ (chance p univ (E i))^j :=
    (all i).trans (thin lo hi mass univ (pass_down X A C x i (A x)))
  let F := fun T => ∀ i : Fin q, E i T
  have positive := prod_nonneg (s := (univ : Finset (Fin q)))
    (fun i _ => chance_pos lo hi univ (E i))
  have joint : (∏ i, chance p univ (E i)) ≤ chance p univ F := by
    simpa [F] using associate lo hi univ univ E (fun i => pass_down X A C x i (A x))
  have power : a^q ≤ (chance p univ F)^j := by
    apply le_trans _ (pow_le_pow_left₀ positive joint j)
    rw [← prod_pow]
    have e : (∏ _ : Fin q, a) = a^q := by simp
    rw [←e]
    exact prod_le_prod (fun _ _ => safe) (fun i _ => each i)
  have eq : chance p univ (accept X A C x) = p^(A x).card * chance p univ F :=
    force p (subset_univ _) (fun T => ∀ i, pass X A C x i T)
  rw [eq,mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (pow_nonneg lo _) (small_power lo hi len) _)
    power (pow_nonneg safe _) (pow_nonneg (pow_nonneg lo _) _)

/-- Keep the thinning exponent integral on both sides. -/
theorem boxes (lo : 0 ≤ p) (hi : p ≤ 1) (mass : 1/2 ≤ (1-p)^j)
    (jp : 0 < j) (safe : 0 ≤ a)
    (size : ∀ x ∈ X, ∀ i, (C x i).card ≤ L)
    (len : ∀ x ∈ X, (A x).card ≤ d)
    (ok : ∀ x ∈ X, ∀ i, a ≤ density (A x) (pass X A C x i)) :
    (X.card : ℚ)^j * ((p^d)^j * a^q) ≤ ((L : ℚ)^q)^j := by
  rcases X.eq_empty_or_nonempty with nul|pos
  · rw [nul,card_empty,Nat.cast_zero,zero_pow jp.ne',zero_mul]
    positivity
  let f := fun x => chance p univ (accept X A C x)
  obtain ⟨x,hx,least⟩ := exists_min_image X f pos
  have s : (X.card : ℚ) * f x ≤ (L : ℚ)^q := by
    calc
      _ = ∑ _ ∈ X, f x := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ y ∈ X, f y := sum_le_sum least
      _ ≤ _ := by
        dsimp only [f]
        rw [chance_sum]
        have r := mono lo hi (univ : Point n)
          (f := fun T => ((X.filter (fun y => accept X A C y T)).card : ℚ))
          (g := fun _ => (L : ℚ)^q) (fun T => by
            simp only
            simpa only [Nat.cast_pow] using
              (Nat.cast_le (α := ℚ)).mpr (bounded X A C size T))
        rwa [fixed] at r
  apply le_trans (mul_le_mul_of_nonneg_left
    (lower X A C lo hi mass safe x (len x hx) (ok x hx)) (pow_nonneg (Nat.cast_nonneg _) j))
  rw [←mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (chance_pos lo hi _ _)) s j

end Product

end Direct.First
