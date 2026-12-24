import Cubic.IrregularData
import Cubic.RateMean

/-!
The signed expansion in Section 6. We work with the unnormalized laws
aᵢ^d so that no cancellations require a nonzero mass hypothesis.
-/
noncomputable section
namespace Cubic.Irregular
open Finset Rate

variable {S : Type*} [Fintype S] {A : Matrix S S ℝ} {m n l : S → ℝ}

noncomputable def mass (m : S → ℝ) := ∑ i, m i

noncomputable def triangleTerm (A : Matrix S S ℝ) (m n l : S → ℝ) :=
  av m (fun i => av n (fun j => av l (fun k => A i j * A j k * A i k)))

def Centred (A : Matrix S S ℝ) (m : S → ℝ) : Prop := ∀ i, av m (A i) = 0

noncomputable def triangleSum (A : Matrix S S ℝ) (m n l : S → ℝ) (t : ℝ) :=
  av m (fun i => av n (fun j => av l (fun k =>
    (1 - t * A i j) * (1 - t * A j k) * (1 - t * A i k))))

theorem constant_mean (m : S → ℝ) (u : ℝ) :
    av m (fun _ => u) = mass m * u := by rw [av,mass,← sum_mul]

theorem centred_column (hs : ∀ i j, A i j = A j i) (hm : Centred A m) (i : S) :
    av m (fun j => A j i) = 0 := (av_congr m fun j => hs j i).trans (hm i)

/-- All one-edge and two-edge selections vanish under the three centred laws. -/
theorem triangle_expansion (hs : ∀ i j, A i j = A j i)
    (hn : Centred A n) (hl : Centred A l) (t : ℝ) :
    triangleSum A m n l t = mass m * mass n * mass l - t ^ 3 * triangleTerm A m n l := by
  have hpair (i j : S) :
      av l (fun k => (1-t*A i j) * (1-t*A j k) * (1-t*A i k)) =
      (1-t*A i j) * mass l + t^2 * av l (fun k => A j k * A i k) -
      t^3 * av l (fun k => A i j * A j k * A i k) := by
    calc
      _ = av l (fun k => (1-t*A i j) -
          ((1-t*A i j)*t) * (A j k + A i k) + t^2 * (A j k * A i k) -
          t^3 * (A i j * A j k * A i k)) :=
        av_congr _ fun _ => by ring
      _ = _ := by
        rw [av_sub,av_add,av_sub,constant_mean,av_mul,av_add,hl j,hl i,av_mul,av_mul]
        ring
  have ht (i : S) : av n (fun j => av l (fun k => A j k * A i k)) = 0 := by
    rw [av_comm]
    simp only [av_right,centred_column hs hn,zero_mul,constant_mean,mul_zero]
  have hp (i : S) : av n (fun j => (1 - t * A i j) * mass l) = mass n * mass l := by
    rw [av_right,av_sub,constant_mean,av_mul,hn i]
    ring
  unfold triangleSum triangleTerm
  simp only [hpair,av_sub,av_add,av_mul,ht,mul_zero,add_zero,hp,constant_mean]
  ring

/-- Any two identical laws force the mixed term to be nonnegative.
The third law may be arbitrary and nonnegative. -/
theorem two_laws (hpsd : ∀ f : S → ℝ, 0 ≤ ∑ i, f i * ∑ j, A i j * f j)
    (m : S → ℝ) (hl : ∀ i, 0 ≤ l i) : 0 ≤ triangleTerm A m m l := by
  unfold triangleTerm
  have he (i : S) : av m (fun j => av l (fun k => A i j * A j k * A i k)) =
      av l (fun k => av m (fun j => A i j * A j k * A i k)) := av_comm _ _ _
  simp only [he]
  rw [av_comm]
  apply av_nn hl
  intro k
  refine (hpsd (fun i => m i * A i k)).trans_eq ?_
  simp only [av,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem rotate_term (hs : ∀ i j, A i j = A j i) (m n l : S → ℝ) :
    triangleTerm A m n l = triangleTerm A n l m := by
  unfold triangleTerm
  rw [av_comm]
  refine av_congr n fun j => ?_
  rw [av_comm]
  exact av_congr l fun k => av_congr m fun i => by rw [hs k i,hs j i]; ring

theorem coincident (hs : ∀ i j, A i j = A j i)
    (hpsd : ∀ f : S → ℝ, 0 ≤ ∑ i, f i * ∑ j, A i j * f j)
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i) (hl : ∀ i, 0 ≤ l i)
    (he : m = n ∨ n = l ∨ l = m) : 0 ≤ triangleTerm A m n l := by
  rcases he with h|h|h
  · rw [h]
    exact two_laws hpsd n hl
  · rw [rotate_term hs,h]
    exact two_laws hpsd l hm
  · rw [rotate_term hs,rotate_term hs n,h]
    exact two_laws hpsd m hn

end Cubic.Irregular
