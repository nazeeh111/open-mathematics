import ColumnEnergy

/-! Collision theorem for the length-nine column products modulo 37. -/
namespace Legendre.Col
open Finset
noncomputable section
set_option maxHeartbeats 1200000

theorem small_flat {l : W} (m : en l ≤ 12024) (c : ℤ)
    (h : ∀ s, (corr l s : F) = (c : F)) (i j : C) : l i = l j := by
  by_cases e : i = j
  · rw [e]
  have low : (l i)^2 + (l j)^2 ≤ en l := by
    have q : ∑ k ∈ ({i,j} : Finset C), (l k)^2 ≤ en l :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => sq_nonneg _)
    simpa [e] using q
  have d := residues_flat c h i j
  by_contra a
  have b : l i - l j ≥ 167 ∨ l i - l j ≤ -167 := by omega
  have u : (l i-l j)^2 ≤ 24048 := by nlinarith [sq_nonneg (l i+l j)]
  rcases b with r|r <;> nlinarith

theorem all_flat {u v : W} (h : ∀ s, corr u s + corr v s = corr u 0 + corr v 0)
    (s : C) : u s = u 0 ∧ v s = v 0 := by
  have diff (x : W) :
      en (fun i => x i - x (i+s)) = 2*corr x 0 - 2*corr x s := by
    have r : ∑ i, (x (i+s))^2 = en x := Equiv.sum_comp (Equiv.addRight s) (fun i => (x i)^2)
    have a : en (fun i => x i - x (i+s)) =
        en x + (∑ i, (x (i+s))^2) - 2*corr x s := by
      simp only [en,corr,← sum_add_distrib,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [a, r, en_corr]
    ring
  have a := diff u
  have b := diff v
  have r := h s
  have f := en_nn (fun i => u i - u (i+s))
  have g := en_nn (fun i => v i - v (i+s))
  have m := congrFun (en_zero (u:=fun i => u i - u (i+s)) (by omega)) 0
  have n := congrFun (en_zero (u:=fun i => v i - v (i+s)) (by omega)) 0
  simp only [zero_add,Pi.zero_apply] at m n
  omega

theorem sum_test {x y : W} (hx : ∑ i, x i = 1) (hy : ∑ i, y i = 1)
    (u v : W) : (∑ s, test x y u v s) = (∑ i, u i) + ∑ i, v i := by
  have change_sum (w : W) (i : C) :
      ∑ s, w (i+s) = ∑ j, w j := Equiv.sum_comp (Equiv.addLeft i) w
  unfold test
  rw [sum_comm]
  simp only [sum_add_distrib,← mul_sum,change_sum,← sum_mul,hx,hy,one_mul]

theorem tri_sum {u : W} (h : Tri u) : -9 ≤ ∑ i, u i ∧ ∑ i, u i ≤ 9 := by
  have a : ∑ _ : C, (-1:ℤ) ≤ ∑ i, u i := sum_le_sum fun i _ => by
    have g := h i
    omega
  have b : ∑ i, u i ≤ ∑ _ : C, (1:ℤ) := sum_le_sum fun i _ => by
    have g := h i
    omega
  simpa [C,ZMod.card] using And.intro a b

theorem tri_test {x y u v : W} (hx : ∑ i, x i = 1) (hy : ∑ i, y i = 1)
    (px : ∀ i, x i % 2 = 1) (py : ∀ i, y i % 2 = 1)
    (hu : Tri u) (hv : Tri v) (hd : ∀ i, 37 ∣ test x y u v i) :
    (∑ i, u i) + (∑ i, v i) = 0 ∧
    (∑ i, test x y u v i) = 0 ∧ ∀ i, 74 ∣ test x y u v i := by
  have r : 37 ∣ (∑ i, test x y u v i) := dvd_sum (fun i _ => hd i)
  have a := tri_sum hu
  have b := tri_sum hv
  have q := sum_test hx hy u v
  have z : (∑ i, u i) + (∑ i, v i) = 0 := by omega
  refine ⟨z,q.trans z,fun s => ?_⟩
  have k : (∑ i, (u (i+s)+v (i+s))) = 0 := by
    rw [sum_add_distrib]
    exact (congrArg₂ (·+·) (Equiv.sum_comp (Equiv.addRight s) u)
      (Equiv.sum_comp (Equiv.addRight s) v)).trans z
  have two : 2 ∣ test x y u v s - ∑ i, (u (i+s)+v (i+s)) := by
    rw [test,← sum_sub_distrib]
    refine dvd_sum fun i _ => ?_
    rw [show x i * u (i+s) + y i * v (i+s) - (u (i+s)+v (i+s)) =
        (x i - 1)*u (i+s) + (y i - 1)*v (i+s) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (by have e := px i; omega) _)
      (dvd_mul_of_dvd_left (by have e := py i; omega) _)
  have t := hd s
  omega

theorem constant_diff {x y u v : W} (hp : Profile x y)
    (hx : ∑ i, x i = 1) (hy : ∑ i, y i = 1)
    (px : ∀ i, x i % 2 = 1) (py : ∀ i, y i % 2 = 1)
    (hu : Tri u) (hv : Tri v) (hd : ∀ i, 37 ∣ test x y u v i) :
    ∀ i, u i = u 0 ∧ v i = -u 0 := by
  obtain ⟨hz,hs,he⟩ := tri_test hx hy px py hu hv hd
  have det := det_corr hp u v
  obtain ⟨nf,small⟩ := no_edge hu hv hz hs he det
  let L := other x y u v
  let e := (∑ i, u i)^2+(∑ i, v i)^2
  have eq (s : C) : corr L s = 668*(corr u s+corr v s)-74*e := by
    have f : corr (test x y u v) s = 0 := by simp [nf,corr]
    exact (show corr L s = corr (test x y u v) s + corr (other x y u v) s by
      rw [f,zero_add]).trans (det s)
  have red : ∀ s, (corr L s : F) = ((-74*e : ℤ) : F) := by
    intro s
    rw [eq]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
      show (668 : F) = 0 by decide,zero_mul,zero_sub,neg_mul]
  have flat := small_flat (l:=L) small _ red
  have r (s : C) : corr L s = corr L 0 := by
    refine sum_congr rfl fun i _ => ?_
    exact congrArg (L i * ·) (flat (i+s) (i+0))
  have ab := all_flat (u:=u) (v:=v) (fun s => by
    have a := r s
    rw [eq,eq] at a
    omega)
  have c : ∑ _ : C, (u 0 + v 0) = 0 :=
    (sum_congr rfl (fun i _ => congrArg₂ (·+·) (ab i).1.symm (ab i).2.symm)).trans
      ((sum_add_distrib).trans hz)
  simp [C,ZMod.card] at c
  intro i
  have g := ab i
  omega

def Signs (a : W) := ∀ i, a i = -1 ∨ a i = 1
def diff (a b : W) (i : C) := (a i - b i)/2

theorem diff_tri {a b : W} (ha : Signs a) (hb : Signs b) :
    Tri (diff a b) ∧ (∀ i, 2*diff a b i = a i - b i) := by
  constructor <;> intro i <;> have r := ha i <;> have t := hb i <;> unfold diff <;> omega

theorem collision {x y a b c d : W} (hp : Profile x y)
    (hx : ∑ i, x i = 1) (hy : ∑ i, y i = 1)
    (px : ∀ i, x i % 2 = 1) (py : ∀ i, y i % 2 = 1)
    (ha : Signs a) (hb : Signs b) (hc : Signs c) (hd : Signs d)
    (h : ∀ i, 37 ∣ test x y a b i - test x y c d i) :
    (a=c ∧ b=d) ∨ ∃ q : ℤ, (q=1 ∨ q= -1) ∧
      ∀ i, a i=q ∧ b i= -q ∧ c i= -q ∧ d i=q := by
  obtain ⟨hu,ea⟩ := diff_tri ha hc
  obtain ⟨hv,eb⟩ := diff_tri hb hd
  have mod37 (s : C) : 37 ∣ test x y (diff a c) (diff b d) s := by
    have t : test x y a b s - test x y c d s =
        2 * test x y (diff a c) (diff b d) s := by
      simp only [test,← sum_sub_distrib,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_add, mul_left_comm 2 (x i), mul_left_comm 2 (y i),ea,eb]
      ring
    have z := h s
    omega
  have v := constant_diff hp hx hy px py hu hv mod37
  by_cases k : diff a c 0 = 0
  · left
    constructor <;> funext i <;> have j := v i <;> have m := ea i <;>
      have n := eb i <;> omega
  refine Or.inr ⟨diff a c 0, by have z := hu 0; omega, ?_⟩
  intro i
  have m := ea i
  have n := eb i
  have j := v i
  have a' := ha i
  have b' := hb i
  have c' := hc i
  have d' := hd i
  omega

theorem opposite_zero {x y : W} (hx : ∑ i, x i = 1) (hy : ∑ i, y i = 1)
    (q : ℤ) (s : C) : test x y (fun _ => q) (fun _ => -q) s = 0 := by
  simp only [test, sum_add_distrib, ← sum_mul, hx, hy, one_mul, add_neg_cancel]

theorem profile_odd {w : ZMod 333 → ℤ} (h : ∀ i, w i = 1 ∨ w i = -1)
    (j : C) : project Nine.π w j % 2 = 1 := by
  have d : 2 ∣ project Nine.π w j - project Nine.π (fun _ => 1) j := by
    rw [project,project,← sum_sub_distrib]
    refine dvd_sum fun i _ => ?_
    by_cases e : Nine.π i = j
    · simp only [e,if_true]
      rcases h i with r|r <;> rw [r] <;> decide
    · simp only [e,if_false,sub_self,dvd_zero]
  rw [project_count,fibers Nine.π Nine.onto 37 (by simp [ZMod.card])] at d
  omega

/-- Every solution supplies a profile that distinguishes all columns
except the two opposite pairs of constant signs. -/
theorem pair_collision {p q : ZMod 333 → ℤ} (h : IsPair p q)
    {a b c d : W} (ha : Signs a) (hb : Signs b) (hc : Signs c) (hd : Signs d)
    (eq : ∀ i, 37 ∣ test (project Nine.π p) (project Nine.π q) a b i -
      test (project Nine.π p) (project Nine.π q) c d i) :
    (a=c ∧ b=d) ∨ ∃ t : ℤ, (t=1 ∨ t= -1) ∧
      ∀ i, a i=t ∧ b i= -t ∧ c i= -t ∧ d i=t :=
  collision (Nine.pair h) ((project_sum ..).trans h.2.1)
    ((project_sum ..).trans h.2.2.1) (profile_odd fun i => (h.1 i).1)
    (profile_odd fun i => (h.1 i).2) ha hb hc hd eq

end
end Legendre.Col
