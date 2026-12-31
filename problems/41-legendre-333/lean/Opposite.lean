import Distance

/-!
Opposite signs are read about independently chosen centers. The counts
below are directed. Each unordered pair away from the center contributes
twice. The finite certificates are separate from these implications.
-/

namespace Legendre.Opposite
open Finset Short

set_option maxHeartbeats 2000000
abbrev I := ZMod 333

def E (a : I → ℤ) (r i : I) : ℤ := (a (i+r) + a (-i+r)) / 2
def U (a : I → ℤ) (r i : I) : ℤ := (a (i+r) - a (-i+r)) / 2
def mixed (a b : I → ℤ) (r t i : I) : ℤ := E a r i + U b t i

def equal (a : I → ℤ) (r : I) : ℤ :=
  ∑ i : I, if i = 0 then 0 else if a (i+r) = a (-i+r) then 1 else 0

def different (a : I → ℤ) (r : I) : ℤ :=
  ∑ i : I, if a (i+r) = a (-i+r) then 0 else 1

theorem total (a : I → ℤ) (r : I) : equal a r + different a r = 332 := by
  calc
    _ = ∑ i : I, if i = 0 then (0:ℤ) else 1 := by
      unfold equal different
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases h : i = 0
      · simp [h]
      · simp [h]
        split <;> simp
    _ = (∑ _ : I, (1:ℤ)) - ∑ i : I, if i = 0 then (1:ℤ) else 0 := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      split <;> norm_num
    _ = _ := by simp [I,ZMod.card]

theorem mass_parts {a : I → ℤ} (ha : ∀ i, a i = 1 ∨ a i = -1) (r : I) :
    mass (E a r) = 1 + equal a r ∧ mass (U a r) = different a r := by
  have first : (1:ℤ) = ∑ i : I, if i = 0 then (1:ℤ) else 0 := by simp
  constructor
  · unfold equal mass
    conv_rhs => lhs; rw [first]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : i = 0
    · subst i
      rcases ha r with p|p <;> norm_num [E,p]
    · rcases ha (i+r) with p|p <;> rcases ha (-i+r) with q|q <;>
        norm_num [E,h,p,q]
  · unfold different mass
    apply sum_congr rfl
    intro i _
    rcases ha (i+r) with p|p <;> rcases ha (-i+r) with q|q <;>
      norm_num [U,p,q]

theorem symmetry {a : I → ℤ} (ha : ∀ i, a i = 1 ∨ a i = -1) (r i : I) :
    E a r (-i) = E a r i ∧ U a r (-i) = -U a r i ∧
    E a r i + U a r i = a (i+r) := by
  unfold E U
  rw [neg_neg]
  rcases ha (i+r) with p|p <;> rcases ha (-i+r) with q|q <;> norm_num [p,q]

theorem split {e u : I → ℤ} (he : ∀ i, e (-i) = e i) (hu : ∀ i, u (-i) = -u i)
    (s : I) : corr (fun i => e i + u i) s = corr e s + corr u s := by
  have h : (∑ i, e i * u (i+s)) = -(∑ i, u i * e (i+s)) := by
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv ((Equiv.addRight s).trans (Equiv.neg I)) _ _ ?_
    intro i
    change e i * u (i+s) = -(u (-(i+s)) * e (-(i+s)+s))
    rw [hu, show -(i+s)+s = -i by rw [neg_add, add_assoc, neg_add_cancel, add_zero], he]
    ring
  simp only [corr, add_mul, mul_add, sum_add_distrib]
  linarith

theorem shift {a : I → ℤ} (ha : ∀ i, a i = 1 ∨ a i = -1) (r s : I) :
    corr (E a r) s + corr (U a r) s = corr a s := by
  rw [← split (fun i => (symmetry ha r i).1) (fun i => (symmetry ha r i).2.1)]
  unfold corr
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ ?_
  intro i
  change (E a r i + U a r i) * (E a r (i+s) + U a r (i+s)) =
    a (i+r) * a (i+r+s)
  rw [(symmetry ha r i).2.2,(symmetry ha r (i+s)).2.2,add_right_comm i]

theorem mixed_corr {a b : I → ℤ} (h : IsPair a b) (r t s : I) :
    corr (mixed a b r t) s + corr (mixed b a t r) s =
      (if s = 0 then 668 else 0) - 2 := by
  have ha := fun i => (h.1 i).1
  have hb := fun i => (h.1 i).2
  unfold mixed
  rw [split (fun i => (symmetry ha r i).1) (fun i => (symmetry hb t i).2.1),
      split (fun i => (symmetry hb t i).1) (fun i => (symmetry ha r i).2.1)]
  linarith [shift ha r s, shift hb t s, pair_corr h s]

theorem mixed_sum {a b : I → ℤ} (h : IsPair a b) (r t : I) :
    ∑ i, mixed a b r t i = 1 := by
  have vanish (v : I → ℤ) (hv : ∀ i, v i = 1 ∨ v i = -1) (k : I) :
      ∑ i, U v k i = 0 := by
    have z := Equiv.sum_comp (Equiv.neg I) (U v k)
    change (∑ i, U v k (-i)) = _ at z
    simp only [(fun i => (symmetry hv k i).2.1), sum_neg_distrib] at z
    omega
  have ha := fun i => (h.1 i).1
  have f : ∑ i, (E a r i + U a r i) = 1 := by
    simp only [(fun i => (symmetry ha r i).2.2)]
    exact (Equiv.sum_comp (Equiv.addRight r) a).trans h.2.1
  rw [sum_add_distrib, vanish a ha r,add_zero] at f
  unfold mixed
  rw [sum_add_distrib,f,vanish b (fun i => (h.1 i).2) t,add_zero]

variable {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]

theorem mixed_mass {a b : I → ℤ} (h : IsPair a b) (r t : I) (π : I →+ D) :
    mass (project π (mixed a b r t)) ≤ 1 + equal a r + different b t := by
  refine (Distance.contraction π _).trans ?_
  rw [← (mass_parts (fun i => (h.1 i).1) r).1,
      ← (mass_parts (fun i => (h.1 i).2) t).2]
  unfold mass mixed
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_add_le _ _

omit [Fintype D] in
theorem parity {a b : I → ℤ} (h : IsPair a b) (r t : I) (π : I →+ D) (j : D) :
    project π (mixed a b r t) j % 2 = project π (mixed b a t r) j % 2 := by
  let v := fun i => (a (i+r) + b (i+t)) / 2
  have f : (fun i => mixed a b r t i + mixed b a t r i) = fun i => v i + v i := by
    funext i
    unfold mixed v
    have x := (symmetry (fun i => (h.1 i).1) r i).2.2
    have y := (symmetry (fun i => (h.1 i).2) t i).2.2
    rcases (h.1 (i+r)).1 with p|p <;> rcases (h.1 (i+t)).2 with q|q <;> omega
  have z := proj_add π (mixed a b r t) (mixed b a t r) j
  rw [f, proj_add] at z
  omega

theorem projected {a b : I → ℤ} (h : IsPair a b) (r t : I) (π : I →+ D) (m : ℕ)
    (fib : ∀ s, (univ.filter fun i => π i = s).card = m) (s : D) :
    corr (project π (mixed a b r t)) s + corr (project π (mixed b a t r)) s =
      (if s = 0 then 668 else 0) - 2*(m:ℤ) := by
  rw [project_corr,project_corr,← proj_add]
  have h1 := funext (mixed_corr h r t)
  rw [h1]
  change project π (fun s => (if s = 0 then 668 else 0) + (-2 : ℤ)) _ = _
  rw [proj_add]
  simp [project, ← sum_filter, fib, eq_comm (a := (0:D)), sub_eq_add_neg, mul_comm]

theorem bound (x y v : D → ℤ) (m : ℤ)
    (rule : ∀ s, corr x s + corr y s = (if s = 0 then 668 else 0) - m)
    (zero : ∑ i, v i = 0) (small : mass x ^ 2 ≤ 668) :
    (668 - mass x ^ 2) * weight v ≤ energy (conv y v) := by
  have key : energy (conv x v) + energy (conv y v) = 668 * energy v := by
    rw [exchange x, exchange y, form, form]
    calc
      _ = ∑ j, ∑ k, ((if j = k then 668 * v j ^ 2 else 0) - v j * v k * m) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro k _
        rw [← mul_add, rule]
        simp only [sub_eq_zero]
        by_cases e : j=k
        · subst k
          simp only [if_true]
          ring
        · simp only [if_neg e]
          ring
      _ = _ := by simp [sum_sub_distrib, ← sum_mul, ← mul_sum, zero, energy]
  refine (mul_le_mul_of_nonneg_left (weight_le v) (sub_nonneg.mpr small)).trans ?_
  linarith [Short.bound x v]

end Legendre.Opposite
