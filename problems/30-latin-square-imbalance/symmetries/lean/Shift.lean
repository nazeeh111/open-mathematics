import Balance
import Mathlib.Algebra.Group.Units.Equiv

/-!
A transversal in a group table. The old ranks F already have a gap at b.
Every formula uses the ordinary distance. No commutativity is assumed.
-/
namespace Balance.Extension
open Finset

def clip (b x y : ℤ) : ℤ := (|x-b| + |y-b| - |x-y|) / 2

theorem clip_identity (b x y : ℤ) :
    2*clip b x y = |x-b| + |y-b| - |x-y| := by
  simp only [clip, abs_eq_max_neg]
  omega

theorem clip_nonnegative (b x y : ℤ) : 0 ≤ clip b x y := by
  simp only [clip, abs_eq_max_neg]
  omega

theorem upper_gap (b x y z : ℤ) (hx : b < x) :
    clip b y z - clip b x y ≤ max 0 (b-y) + max 0 (y-x) := by
  simp only [clip, abs_eq_max_neg]
  omega

theorem crossing (b x y z : ℤ) (hu : b ≤ x) (hv : b ≤ y) (hz : z ≤ b) :
    clip b x y - clip b x z = min x y - b := by
  simp only [clip, abs_eq_max_neg]
  omega

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable (F : G → ℤ) (s : Equiv.Perm G) (b : ℤ)

/-- The symbol none is the new column, on the old rows. -/
def entry (i : G) : Option G → ℤ
  | none => F (i * s i)
  | some c => if c = s i then b else F (i*c)

def dist (i j : G) : ℤ := ∑ c, |entry F s b i c - entry F s b j c|

def shift (P : G → ℤ) (h : G) : ℤ := ∑ z, |P z - P (h*z)|

def move (i j : G) := |b-F (j*s i)| - |F (i*s i)-F (j*s i)|

theorem replace (i j : G) (ne : i ≠ j) :
    dist F s b i j =
    |F (i*s i)-F (j*s j)| + (∑ c, |F (i*c)-F (j*c)|) +
      move F s b i j + move F s b j i := by
  have hne := s.injective.ne ne
  have each (c : G) :
      |entry F s b i (some c) - entry F s b j (some c)| =
        |F (i*c) - F (j*c)| +
        (if s i = c then move F s b i j else 0) +
        (if s j = c then move F s b j i else 0) := by
    by_cases h : c = s i
    · subst c
      simp only [entry, if_true, if_neg hne, if_neg (Ne.symm hne), move]
      omega
    by_cases k : c = s j
    · subst c
      simp only [entry, if_true, if_neg hne, if_neg (Ne.symm hne), move]
      rw [abs_sub_comm (F (i*s j)) b, abs_sub_comm (F (i*s j)) (F (j*s j))]
      omega
    simp [entry,h,k,Ne.symm h,Ne.symm k]
  unfold dist
  rw [Fintype.sum_option]
  simp_rw [each, sum_add_distrib]
  simp only [entry, sum_ite_eq, mem_univ, if_true]
  omega

private theorem expansion (h i : G) (hh : h ≠ 1) :
    dist F s b i (h*i) =
      |F (i*s i)-F ((h*i)*s (h*i))| + shift F h +
        move F s b i (h*i) + move F s b (h*i) i := by
  have ne : i ≠ h*i := fun e => hh (mul_right_cancel (e.symm.trans (one_mul i).symm))
  have sum : (∑ c, |F (i*c) - F ((h*i)*c)|) = shift F h := by
    simpa only [Equiv.coe_mulLeft, mul_assoc, shift] using
      Equiv.sum_comp (Equiv.mulLeft i) (fun z => |F z - F (h*z)|)
  rw [replace F s b i (h*i) ne,sum]

theorem orbit_pair (h i : G) (hh : h ≠ 1) :
    dist F s b i (h*i) =
      shift F h + 2*(clip b (F (i*s i)) (F ((h*i)*s i)) +
        clip b (F ((h*i)*s (h*i))) (F (i*s (h*i))) -
        clip b (F (i*s i)) (F ((h*i)*s (h*i)))) := by
  rw [expansion F s b h i hh,mul_sub,mul_add,
      clip_identity,clip_identity,clip_identity]
  unfold move
  rw [abs_sub_comm b, abs_sub_comm b]
  ring

omit [DecidableEq G] in
theorem inverse_shift (P : G → ℤ) (h : G) : shift P h⁻¹ = shift P h := by
  have e := Equiv.sum_comp (Equiv.mulLeft h) (fun z => |P z - P (h⁻¹*z)|)
  simp only [Equiv.coe_mulLeft,inv_mul_cancel_left] at e
  refine e.symm.trans ?_
  exact sum_congr rfl (fun _ _ => abs_sub_comm _ _)

theorem orbit_total (T : Equiv.Perm G) (hs : ∀ i, T i = i*s i)
    (h : G) (hh : h ≠ 1) :
    ∑ i, dist F s b i (h*i) =
      (Fintype.card G - 2 : ℤ) * shift F h +
      2*(∑ z, |F z-b|) + shift (fun i => F (T i)) h := by
  have u (k : G) :
      (∑ i, move F s b i (k*i)) = (∑ z, |F z-b|) - shift F k := by
    have eq (i : G) : move F s b i (k*i) = |F (k*T i)-b| - |F (T i) - F (k*T i)| := by
      rw [move, hs, mul_assoc, abs_sub_comm b]
    simp_rw [eq,sum_sub_distrib]
    have a := Equiv.sum_comp (T.trans (Equiv.mulLeft k)) (fun z => |F z-b|)
    have d := Equiv.sum_comp T (fun z => |F z - F (k*z)|)
    simp only [Equiv.trans_apply,Equiv.coe_mulLeft] at a
    exact congrArg₂ (· - ·) a d
  have v : (∑ i, move F s b (h*i) i) = (∑ z, |F z-b|) - shift F h := by
    have e := Equiv.sum_comp (Equiv.mulLeft h) (fun z => move F s b z (h⁻¹*z))
    simp only [Equiv.coe_mulLeft,inv_mul_cancel_left] at e
    rw [e,u,inverse_shift]
  have form (i : G) :
      dist F s b i (h*i) = |F (T i)-F (T (h*i))| + shift F h +
        move F s b i (h*i) + move F s b (h*i) i := by
    rw [hs,hs]
    exact expansion F s b h i hh
  simp_rw [form,sum_add_distrib]
  rw [v,u,sum_const,card_univ,nsmul_eq_mul]
  change shift (fun i => F (T i)) h + _ + _ + _ = _
  ring

#print axioms clip_identity
#print axioms clip_nonnegative
#print axioms upper_gap
#print axioms crossing
#print axioms replace
#print axioms orbit_pair
#print axioms inverse_shift
#print axioms orbit_total
end Balance.Extension
