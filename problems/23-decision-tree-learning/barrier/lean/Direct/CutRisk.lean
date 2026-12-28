import Direct.CutFlat

/-! Accumulated error from statistical stops and decisions at the horizon. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

variable {I : Type} [DecidableEq I] [Fintype I]

def err (f g : Word I → Bool) (C : Set (Word I)) :=
  mass {x ∈ C | f x ≠ g x}

theorem err_le (f g : Word I → Bool) (C : Set (Word I)) :
    err f g C ≤ mass C := mass_le (fun _ h => h.1)

theorem err_next (f : Word I → Bool) (C : Set (Word I))
    (i : I) (b : Bool) (u w : Budget.Tree I) :
    err f (attach i b u w).read C ≤
      err f u.read (face C i b) + err f w.read (face C i (!b)) := by
  apply cover_mass
  rintro x ⟨h,e⟩
  by_cases p : x i = b
  · left
    refine ⟨⟨h,p⟩,?_⟩
    cases b <;> simpa [attach,Budget.Tree.read,p] using e
  · right
    have a : x i = (!b) := by cases b <;> cases v : x i <;> simp_all
    refine ⟨⟨h,a⟩,?_⟩
    cases b <;> simpa [attach,Budget.Tree.read,a] using e

/-- Add one level. Each child is half as likely as its parent. -/
theorem bill {d r x y z k l n e : ℕ} (pos : 0 < r)
    (step : z ≤ x+y) (left : 2*k = n) (right : 2*l = n)
    (a : 2^d*x ≤ profile d (r-1)*(2^d*e + k))
    (b : 2^d*y ≤ profile d r*(2^d*e + l)) :
    2^(d+1)*z ≤ profile (d+1) r * (2^(d+1)*e+n) := by
  have m : profile (d+1) r = profile d (r-1) + profile d r := by
    cases r with
    | zero => omega
    | succ r => rw [profile,Nat.add_sub_cancel]
  calc
    _ ≤ 2^(d+1)*(x+y) := Nat.mul_le_mul_left _ step
    _ = 2 * (2^d*x + 2^d*y) := by ring
    _ ≤ 2 * (profile d (r-1)*(2^d*e+k) + profile d r*(2^d*e+l)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add a b)
    _ = _ := by
      have same : l = k := by omega
      rw [m,← left,same]
      ring

variable {A : Rules I} {S : Finset I} {C : Set (Word I)}
  {f : Word I → Bool} {t : Budget.Tree I} {r d e : ℕ}

def honest (A : Rules I) (f : Word I → Bool) (e : ℕ) :
    ℕ → Finset I → Set (Word I) → Prop
  | 0, _, _ => True
  | d+1, S, C =>
      (∀ b, A C = some b → err f (fun _ => b) C ≤ e) ∧
      ∀ i ∈ S, ∀ b, honest A f e d (S.erase i) (face C i b)

theorem loss (p : Run A d S C r t) (h : flat S C) (ok : honest A f e d S C) :
    2^d * err f t.read C ≤ profile d r * (2^d*e + mass C) := by
  induction p with
  | edge r S C b =>
    simp only [profile, pow_zero, one_mul]
    exact (err_le _ _ _).trans (Nat.le_add_left ..)
  | @early r d S C b eq =>
    rw [honest] at ok
    have bound := Nat.mul_le_mul_left (2^(d+1)) (ok.1 b eq)
    apply bound.trans
    exact (Nat.le_add_right _ (mass C)).trans
      (Nat.le_mul_of_pos_left _ (profile_pos _ _))
  | @split r d S C i b u w pos m _ _ lo hi =>
    rw [honest] at ok
    exact bill pos (err_next _ _ _ _ _ _) (twice h m b) (twice h m (!b))
      (lo (stays_flat h) (ok.2 i m b)) (hi (stays_flat h) (ok.2 i m (!b)))

end Direct.Cut
