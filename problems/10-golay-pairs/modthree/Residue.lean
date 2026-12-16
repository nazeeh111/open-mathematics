import BinaryChain
import Mathlib.Algebra.Field.ZMod

/-! A rational number with a specified residue in the field of three
elements. All lifting uses an explicit numerator and unit denominator. -/
namespace RationalGolay
namespace Three
set_option maxHeartbeats 500000
set_option Elab.async false
abbrev F := ZMod 3
local instance threePrime : Fact (Nat.Prime 3) := ⟨by decide⟩

def Res (x : ℚ) (u : F) := ∃ a b : ℤ, (b : F) ≠ 0 ∧
    (a : ℚ) = x*b ∧ (a : F) = u*b

variable {x y : ℚ} {u v : F}

theorem Res.intVal (a : ℤ) : Res (a : ℚ) (a : F) :=
  ⟨a,1,by simp,by simp,by simp⟩

theorem Res.natVal (n : ℕ) : Res (n : ℚ) (n : F) := by
  simpa only [Int.cast_natCast] using Res.intVal (n : ℤ)

theorem r0 : Res 0 0 := by simpa using Res.intVal 0
theorem r1 : Res 1 1 := by simpa using Res.intVal 1
theorem r2 : Res 2 2 := by simpa using Res.intVal 2

theorem Res.unique (e : Res x u) (f : Res x v) : u=v := by
  obtain ⟨a,b,hb,aa,ab⟩ := e
  obtain ⟨c,d,hd,cc,cd⟩ := f
  have t : (a : ℚ)*d=(c : ℚ)*b := by rw [aa,cc]; ring
  have ti : a*d=c*b := by exact_mod_cast t
  have tr := congrArg (fun a : ℤ => (a : F)) ti
  simp only [Int.cast_mul,ab,cd] at tr
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  calc
    _ = u*b*d := by ring
    _ = v*d*b := tr
    _ = _ := by ring

theorem Res.add (e : Res x u) (f : Res y v) : Res (x+y) (u+v) := by
  obtain ⟨a,b,hb,aa,ab⟩ := e
  obtain ⟨c,d,hd,cc,cd⟩ := f
  refine ⟨a*d+c*b,b*d,by rw [Int.cast_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · simp only [Int.cast_add,Int.cast_mul,aa,cc]; ring
  · simp only [Int.cast_add,Int.cast_mul,ab,cd]; ring

theorem Res.sub (e : Res x u) (f : Res y v) : Res (x-y) (u-v) := by
  obtain ⟨a,b,hb,aa,ab⟩ := e
  obtain ⟨c,d,hd,cc,cd⟩ := f
  refine ⟨a*d-c*b,b*d,by rw [Int.cast_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · simp only [Int.cast_sub,Int.cast_mul,aa,cc]; ring
  · simp only [Int.cast_sub,Int.cast_mul,ab,cd]; ring

theorem Res.mul (e : Res x u) (f : Res y v) : Res (x*y) (u*v) := by
  obtain ⟨a,b,hb,aa,ab⟩ := e
  obtain ⟨c,d,hd,cc,cd⟩ := f
  refine ⟨a*c,b*d,by rw [Int.cast_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · simp only [Int.cast_mul,aa,cc]; ring
  · simp only [Int.cast_mul,ab,cd]; ring

theorem Res.div (e : Res x u) (f : Res y v) (nv : v≠0) : Res (x/y) (u/v) := by
  obtain ⟨a,b,hb,aa,ab⟩ := e
  have ny : y≠0 := by
    intro eq
    exact nv (f.unique (by rw [eq]; exact r0))
  obtain ⟨c,d,hd,cc,cd⟩ := f
  refine ⟨a*d,b*c,?_,?_,?_⟩
  · rw [Int.cast_mul,cd]
    exact mul_ne_zero hb (mul_ne_zero nv hd)
  · simp only [Int.cast_mul,aa,cc]
    field_simp
    ring
  · simp only [Int.cast_mul,ab,cd]
    field_simp
    ring

lemma den : ∀ u : F, 1+u^2≠0 := by decide

theorem Res.norm (e : Res x u) : Res (1+x^2) (1+u^2) := by
  simpa only [pow_two] using r1.add (e.mul e)

lemma weight : ∀ u : F, 1+u^2=(-1:F)^(if u=0 then 0 else 1 : ℕ) := by decide

#print axioms Res.unique
#print axioms Res.div
end Three
end RationalGolay
