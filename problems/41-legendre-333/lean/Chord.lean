import LocalPower

/-!
Order-three permutations of 333 signs. The majority on each orbit is
invariant. Equal autocorrelations make two differences determine a
character value whenever the determinant is nonzero. The identities
below also apply in the finite fields used for the checks.
-/

namespace Legendre.Chord

open Finset
open LocalPower
set_option maxHeartbeats 2000000

def majority (a b c : ℤ) : ℤ := if a=b ∨ a=c then a else b
def minority (a b c : ℤ) : ℤ := if a=majority a b c then 0 else a
def miss (a b : ℤ) : ℤ := if a=b then 0 else 1
def mixed (a b c : ℤ) : ℤ := if a=b ∧ b=c then 0 else 1

theorem triple {a b c : ℤ} (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (hc : c=1 ∨ c= -1) :
    majority a b c = majority b c a ∧
    a = majority a b c + 2 * minority a b c ∧
    |minority a b c| + |minority b c a| + |minority c a b| = mixed a b c ∧
    miss a b + miss b c + miss c a = 2 * mixed a b c := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> decide

def changes (T : I ≃ I) (x : I → ℤ) : I → ℤ :=
  fun i => minority (x i) (x (T i)) (x (T (T i)))

theorem orbit_cost (T : I ≃ I) (three : ∀ i, T (T (T i)) = i)
    (x : I → ℤ) (sign : ∀ i, x i = 1 ∨ x i = -1) :
    ∑ i, miss (x i) (x (T i)) = 2 * ∑ i, |changes T x i| := by
  let d := fun i => miss (x i) (x (T i))
  let w := fun i => |changes T x i|
  have e : (∑ i, (d i + d (T i) + d (T (T i)))) =
      2 * ∑ i, (w i + w (T i) + w (T (T i))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    obtain ⟨_,_,a,b⟩ := triple (sign i) (sign (T i)) (sign (T (T i)))
    dsimp only [d,w,changes]
    simp only [three]
    rw [a, b]
  have cycle (f : I → ℤ) : (∑ i, (f i + f (T i) + f (T (T i)))) =
      3 * ∑ i, f i := by
    have h : (∑ i, f (T (T i))) = ∑ i, f (T i) :=
      Equiv.sum_comp T (fun i => f (T i))
    rw [sum_add_distrib, sum_add_distrib, h, Equiv.sum_comp T f]
    ring
  rw [cycle d, cycle w] at e
  change (∑ i, d i) = 2 * ∑ i, w i
  linarith

theorem transport (T : I ≃ I) (h : I → I)
    (linear : ∀ i s, T (i+s) = T i + h s) (x : I → ℤ) (s : I) :
    corr (fun i => x (T i)) s = corr x (h s) := by
  unfold corr
  simp only [linear]
  exact Equiv.sum_comp T (fun i => x i * x (i+h s))

theorem inherited {a b : I → ℤ} (H : IsPair a b) (h : I ≃ I)
    (hz : h 0 = 0) (fix : ∀ s, corr a (h s) = corr a s) (s : I) :
    corr b (h s) = corr b s := by
  have g : h s = 0 ↔ s = 0 := by
    exact ⟨fun e => h.injective (e.trans hz.symm), fun e => e ▸ hz⟩
  by_cases q : s = 0
  · rw [g.mpr q, q]
  · have u := H.2.2.2 (h s) (mt g.mp q)
    rw [fix] at u
    exact add_left_cancel (u.trans (H.2.2.2 s q).symm)

variable {R : Type} [CommRing R]

theorem determinant {x X y Y z Z : R}
    (h : X*x = Y*y) (k : X*x = Z*z) :
    x * ((X-Y)*(x-z) - (X-Z)*(x-y)) =
      (x-y)*(x-z)*((X-Y)-(X-Z)) := by
  have step (u U : R) (p : X*x = U*u) :
      x*(X-U) + X*(x-u) = (x-u)*(X-U) := by
    calc
      _ = (x-u)*(X-U) + (X*x - U*u) := by ring
      _ = _ := by rw [p, sub_self, add_zero]
  calc
    _ = (x*(X-Y) + X*(x-y))*(x-z) -
        (x*(X-Z) + X*(x-z))*(x-y) := by ring
    _ = _ := by rw [step y Y h, step z Z k]; ring

theorem spectral (e : I → R) (add : ∀ i j, e (i+j) = e i * e j)
    (x y z : I → ℤ) (hy : corr x = corr y) (hz : corr x = corr z) :
    let E := value e x - value e y
    let F := value e x - value e z
    let u := value (fun i => e (-i)) x - value (fun i => e (-i)) y
    let v := value (fun i => e (-i)) x - value (fun i => e (-i)) z
    value e x * (u*F - v*E) = E*F*(u-v) := by
  have same (w : I → ℤ) (eq : corr x = corr w) : power e x = power e w := by
    rw [← transform e add, ← transform e add, eq]
  exact determinant (same y hy) (same z hz)

theorem sparse (e : I → R) (T : I ≃ I) (three : ∀ i, T (T (T i)) = i)
    (x : I → ℤ) (sign : ∀ i, x i = 1 ∨ x i = -1) :
    value e x - value e (fun i => x (T i)) =
      2 * (value e (changes T x) - value e (fun i => changes T x (T i))) := by
  unfold value
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  have h : x i - x (T i) = 2 * (changes T x i - changes T x (T i)) := by
    obtain ⟨m,n,_⟩ := triple (sign i) (sign (T i)) (sign (T (T i)))
    have p := (triple (sign (T i)) (sign (T (T i))) (sign i)).2.1
    unfold changes
    rw [three i]
    linarith
  rw [← sub_mul, ← sub_mul, ← Int.cast_sub, h]
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub]
  ring

/- An inconsistent row with zero determinant is still an obstruction.
   No cancellation is used in the ring identity above. -/
theorem singular {x X y Y z Z : R}
    (h : X*x = Y*y) (k : X*x = Z*z)
    (det : (X-Y)*(x-z) - (X-Z)*(x-y) = 0) :
    (x-y)*(x-z)*((X-Y)-(X-Z)) = 0 := by
  rw [← determinant h k, det, mul_zero]

theorem unique {F : Type} [Field F] {x d n : F}
    (eq : x*d=n) (nz : d ≠ 0) : x = n/d := by
  exact (eq_div_iff nz).2 eq

/- The hypothesis is the integer form of the squared length of the
   primitive component. Its derivation by orthogonal projections is
   separate from this bound. -/
theorem mass {w e111 e9 e3 : ℤ} (a : e111 ≤ 551) (b : e9 ≤ 585)
    (c : 3 ≤ e3)
    (eq : 4*w = 333^2 * 333 - 36963*e111 - 2997*e9 + 999*e3) :
    333^2 * 133 < 4*w := by
  linarith

/- Integer norm identities for a word with one central change paired
   with one with two central changes. The two signs at the latter
   changes have equal or opposite values after normalization. -/
theorem parallel {a b w v : R} (add : w+v = -1) (mul : w*v = 1)
    (h : (a+b+w)*(a+b+v) + a*b = 164) :
    (5*(a+b)-2)^2 - 5*(a-b)^2 = 3264 := by
  calc
    _ = 20*((a+b+w)*(a+b+v) + a*b)
       - 20*(a+b)*(w+v+1) - 20*(w*v) + 4 := by ring
    _ = _ := by rw [h,add,mul]; ring

theorem antiparallel {a b w v : R} (add : w+v = -1) (mul : w*v = 1)
    (h : (w-(a-b))*(v+(a-b)) + a*b = 164) :
    5*(a+b)^2 - (5*(a-b)-2*(w-v))^2 = 3272 := by
  calc
    _ = 20*((w-(a-b))*(v+(a-b)) + a*b)
       - 4*(w+v)^2 - 4*(w*v) := by ring
    _ = _ := by rw [h,add,mul]; ring

end Legendre.Chord
