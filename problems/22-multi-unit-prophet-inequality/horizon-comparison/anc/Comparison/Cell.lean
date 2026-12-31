import Comparison.Support
import Prophet58.ChannelTranslate

/-!
On the cell containing the point of tangency, the two children may
use different profiles and different translates. Each translate has
two possible middle ordinates. Their choices are independent.
-/
namespace Prophet58.Support
noncomputable section
open Channel Set

/-- A Bernstein ordinate of the translated profile a above the
supporting line to b. The shift z is measured to the left. -/
def ex (a b : Profile) (i d : ℤ) (z : ℝ) (mid side : Bool) : ℝ :=
  (if mid then middleV a (i-d) (z-d) side else leftV a (i-d) (z-d)) +
    z*speedAt b i mid - controlAt b i mid

/-- The left endpoint, four possible middle ordinates and right endpoint.
The first child lies u to the right of the contact point, the second v
to its left. Both shifts can be signed. -/
def CellBound (a b : Profile) (i dU dV : ℤ) (u v M N C : ℝ) : Prop :=
  let good := fun k mid s₁ s₂ =>
    M * ex a b k dU (-u) mid s₁ + N * ex b b k dV v mid s₂ ≤ C
  good i false false false ∧ (∀ s₁ s₂, good i true s₁ s₂) ∧
    good (i+1) false false false

variable {a b : Profile} {i dU dV : ℤ} {x z t u v K M N C μ : ℝ} {j : ℕ}

theorem ex_bound (a b : Profile) (i d : ℤ) (hz : z-d ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : x = (i:ℝ)+t-z) :
    ∃ e, heightAt a x - (heightAt b (i+t) + (x-(i+t))*slopeAt b (i+t)) ≤
      quad (ex a b i d z false false) (ex a b i d z true e)
        (ex a b (i+1) d z false false) t := by
  obtain ⟨e,h⟩ := translated a (i-d) hz ht
  rw [show ((i-d:ℤ):ℝ)+t-(z-d) = x by rw [hx]; push_cast; ring] at h
  refine ⟨e,(sub_le_sub h le_rfl).trans_eq ?_⟩
  rw [(on_cell b i ht).1,(on_cell b i ht).2,express_piece,express_grad,
    show x-((i:ℝ)+t) = -z by rw [hx]; ring]
  simp only [translate,ex,if_true,Bool.false_eq_true,if_false,
    show i+1-d = i-d+1 by omega,quad]
  ring

private theorem combine (M N a b c d e f t : ℝ) :
    M * quad a b c t + N * quad d e f t =
      quad (M*a+N*d) (M*b+N*e) (M*c+N*f) t := by
  unfold quad
  ring

/-- Interpolate a fixed weighted sum. The weights need only be nonnegative. -/
theorem cell_bound (hM : 0 ≤ M) (hN : 0 ≤ N) (ht : t ∈ Icc (0:ℝ) 1)
    (hu : -u-dU ∈ Icc (0:ℝ) 1) (hv : v-dV ∈ Icc (0:ℝ) 1)
    (hx : x = (i:ℝ)+t+u) (hz : z = u+v)
    (h : CellBound a b i dU dV u v M N C) :
    M * (heightAt a x - (heightAt b (i+t) + (x-(i+t))*slopeAt b (i+t))) +
    N * (heightAt b (x-z) - (heightAt b (i+t) + (x-z-(i+t))*slopeAt b (i+t))) ≤ C := by
  obtain ⟨l,hl⟩ := ex_bound a b i dU hu ht (show x = (i:ℝ)+t-(-u) by rw [sub_neg_eq_add,hx])
  obtain ⟨r,hr⟩ := ex_bound b b i dV hv ht (show x-z = (i:ℝ)+t-v by rw [hx,hz]; ring)
  refine (add_le_add (mul_le_mul_of_nonneg_left hl hM)
    (mul_le_mul_of_nonneg_left hr hN)).trans ?_
  rw [combine]
  exact (quad_mono ht h.1 (h.2.1 l r) h.2.2).trans_eq (quad_constant C t)

/-- The same point of contact works for every nonnegative test parameter. -/
theorem cell_test (hb : Bent b) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (ht : t ∈ Icc (0:ℝ) 1) (hu : -u-dU ∈ Icc (0:ℝ) 1) (hv : v-dV ∈ Icc (0:ℝ) 1)
    (hx : x = (i:ℝ)+t+u) (hz : z = u+v)
    (h : ∀ l : ℝ, 0 ≤ l → CellBound a b i dU dV u v M (l*K) (μ*l^(j+1))) :
    Test K M μ j (heightAt a) (heightAt b) x z :=
  on_spline hb (i+t) fun l hl => cell_bound hM (mul_nonneg hl hK) ht hu hv hx hz (h l hl)

end
end Prophet58.Support
