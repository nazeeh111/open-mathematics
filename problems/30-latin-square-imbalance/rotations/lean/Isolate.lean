import Orbit
import Forced

/-! Every low or high run outside the forced segment is a singleton. -/

namespace Balance.Rotation
open Finset Function
variable {n : ℕ} [NeZero n]

lemma isolated_low (P : Layout n) (hn : n = 7 ∨ n = 10)
    (hp : P.window) (h : Stable P) (g : Stable (rotate P 1 (by omega)))
    (i : Fin n) (l k : ℕ) (hl : l ≤ n/2+1) (h₁ : l/2 ≤ k) (hk : k < n) :
    let T := advance P (d:=1) (by omega)
    l ≤ profile P T i k ∨ l ≤ profile P T i (k+1) := by
  intro T
  by_cases hz : l = 0
  · left
    subst l
    unfold profile entry rank
    omega
  let f (u : Fin n) := P.pos u (atZero P i)
  let w (u : Fin n) := bit (f u) l
  have hw (u : Fin n) : w u = 0 ∨ w u = 1 := by
    unfold w bit; split <;> simp
  have hT : Long T := advance_long P (by omega) h g
  have hi : Set.InjOn (fun j => T^[j] i) ↑(range (l/2)) := by
    intro a ha b hb e
    simp only [mem_coe, mem_range] at ha hb
    exact orbit_unique T hT i (by omega : a < n) (by omega : b < n) e
  have lowAt (u : ℕ) (hu : u ≤ l/2) : w (T^[u] i) = 1 := by
    have up := (cone P (by omega) h g i u (by omega)).2
    have he : profile P T i u < l := by
      change profile P T i u ≤ _ at up
      split at up <;> omega
    unfold w bit
    apply if_pos
    change ((f (T^[u] i)).val:ℤ) < l at he
    omega
  have ht (j : ℕ) (hj : j < l/2) :
      w (T^[j] i) = 1 ∧ w (T (T^[j] i)) = 1 := by
    rw [←iterate_succ_apply' T j]
    exact ⟨lowAt _ hj.le, lowAt _ hj⟩
  have he := forced P hn hp h g (atZero P i) (l:=l) (by omega)
  have hb : ∑ u, w u = (l:ℤ) := Frame.before_card (P.col (atZero P i)) l (by omega)
  have eq : (∑ u, |w u-w (T u)|) = 2*(∑ u, w u)-2*↑(l/2) := by
    rw [hb]
    rw [budget,if_pos hl] at he
    exact he
  have diff (j : ℕ) (hj : j < l/2) : T^[k] i ≠ T^[j] i := by
    intro e
    have := orbit_unique T hT i hk (by omega : j < n) e
    omega
  have m := unique_internal w hw T _ _ hi ht eq _ diff
  change w (T^[k] i) ≠ 1 ∨ w (T (T^[k] i)) ≠ 1 at m
  rw [←iterate_succ_apply' T k] at m
  change w (T^[k] i) ≠ 1 ∨ w (T^[k+1] i) ≠ 1 at m
  change l ≤ ((f (T^[k] i)).val:ℤ) ∨ l ≤ ((f (T^[k+1] i)).val:ℤ)
  unfold w bit at m
  split_ifs at m <;> omega

lemma isolated_high (P : Layout n) (hn : n=7 ∨ n=10)
    (hp : P.window) (h : Stable P) (g : Stable (rotate P 1 (by omega)))
    (i : Fin n) (l k : ℕ) (hl : n/2+1 < l) (h₁ : l < n) (hq : n-l ≤ 3) :
    let T := advance P (d:=1) (by omega)
    profile P T i k < l ∨ profile P T i (k+1) < l := by
  intro T
  let f (u : Fin n) := P.pos u (atZero P i)
  let w (u : Fin n) := 1-bit (f u) l
  have hw (u : Fin n) : w u = 0 ∨ w u = 1 := by
    unfold w bit; split <;> simp
  have hs : ∑ u, bit (f u) l = (l:ℤ) := Frame.before_card (P.col (atZero P i)) l h₁.le
  have hb : ∑ u, w u = (n:ℤ)-l := by simp [w, sum_sub_distrib,hs]
  have he := forced P hn hp h g (atZero P i) h₁
  have eq : (∑ u, |w u-w (T u)|) = 2*(∑ u, w u)-2*↑(0:ℕ) := by
    have hc : (∑ u, |w u-w (T u)|) = crossings f T l := by
      apply sum_congr rfl
      intro u _
      unfold w
      rw [show 1-bit (f u) l-(1-bit (f (T u)) l) =
        -(bit (f u) l-bit (f (T u)) l) by ring,abs_neg]
    rw [hc,hb]
    change crossings f T l = budget n l at he
    rw [he,budget,if_neg (by omega : ¬ l ≤ n/2+1)]
    omega
  have m := unique_internal w hw T (fun _ => i) 0 (by simp)
    (by simp) eq (T^[k] i) (by simp)
  rw [← iterate_succ_apply' T k] at m
  change w (T^[k] i) ≠ 1 ∨ w (T^[k+1] i) ≠ 1 at m
  change ((f (T^[k] i)).val:ℤ) < l ∨ ((f (T^[k+1] i)).val:ℤ) < l
  unfold w bit at m
  split_ifs at m <;> omega

end Balance.Rotation
