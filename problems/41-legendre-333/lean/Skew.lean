import Coverage

/-!
A skew 37-margin and an even 37-margin are incompatible, even
with independently chosen centers. The obstruction uses 23^6 = -1
modulo 37 followed by a second divisibility test over the integers.
-/
namespace Legendre.Skew
open Finset

abbrev C := ZMod 37
abbrev F := ZMod 23
abbrev R := AddMonoidAlgebra F C

local instance : CharP R 23 where
  cast_eq_zero_iff n := by
    rw [AddMonoidAlgebra.natCast_def]
    change Finsupp.single (0 : C) (n : F) = 0 ↔ _
    rw [Finsupp.single_eq_zero, ZMod.natCast_zmod_eq_zero_iff_dvd]

local instance : ExpChar R 23 := ExpChar.prime (by decide)
local instance : ExpChar F 23 := ExpChar.prime (by decide)

noncomputable def word (v : C → ℤ) : R :=
  ∑ i, AddMonoidAlgebra.single i (v i : F)

theorem atIndex (v : C → ℤ) (i : C) : word v i = (v i : F) := by
  rw [word, show ∀ f : C → R, (∑ j, f j) i = ∑ j, (f j) i from
    fun _ => Finsupp.finset_sum_apply _ _ _]
  simp only [AddMonoidAlgebra.single_apply, sum_ite_eq', mem_univ, if_true]

theorem frob (v : C → ℤ) :
    word v ^ ((23 : ℕ)^6) = word (fun i => v (-i)) := by
  change iterateFrobenius R 23 6
    (∑ i, AddMonoidAlgebra.single i (v i : F)) = _
  rw [map_sum, word]
  refine Fintype.sum_equiv (Equiv.neg C) _ _ ?_
  intro i
  change (AddMonoidAlgebra.single i (v i : F)) ^ ((23:ℕ)^6) =
    AddMonoidAlgebra.single (-i) (v (- -i) : F)
  have k : ((23:ℕ)^6) • i = -i := by
    rw [nsmul_eq_mul, show (((23:ℕ)^6 : ℕ) : C) = -1 by decide, neg_one_mul]
  have hh : (v i : F) ^ ((23:ℕ)^6) = (v i : F) :=
    map_intCast (iterateFrobenius F 23 6) _
  rw [AddMonoidAlgebra.single_pow, k, hh, neg_neg]

theorem normCoeff (v : C → ℤ) (s : C) :
    (word v ^ ((23:ℕ)^6) * word v) s = (corr v s : F) := by
  rw [frob, show word (fun i => v (-i)) * word v =
      ∑ i, AddMonoidAlgebra.single i (v (-i) : F) * word v from sum_mul ..,
      show ∀ f : C → R, (∑ i, f i) s = ∑ i, (f i) s from
        fun _ => Finsupp.finset_sum_apply _ _ _, corr, Int.cast_sum]
  refine Fintype.sum_equiv (Equiv.neg C) _ _ ?_
  intro i
  change (AddMonoidAlgebra.single i (v (-i) : F) * word v) s =
    ((v (-i) * v (-i+s) : ℤ) : F)
  rw [AddMonoidAlgebra.single_mul_apply, atIndex, Int.cast_mul]

theorem twice (v : C → ℤ) (h : ∀ s, (23:ℤ) ∣ corr v s) :
    (529:ℤ) ∣ corr v 0 := by
  have hm : word v ^ ((23:ℕ)^6) * word v = 0 := by
    apply Finsupp.ext
    intro i
    change _ = (0:F)
    rw [normCoeff, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h i
  have hz : word v = 0 := by
    have iter : (word v ^ ((23:ℕ)^6)) ^ ((23:ℕ)^6) = word v := by
      rw [frob, frob]
      simp only [neg_neg]
    calc
      word v = word v ^ ((23^6 : ℕ) * 23^6) := by rw [pow_mul, iter]
      _ = word v ^ ((23:ℕ)^6) * word v * word v ^ (23^6*23^6-(23^6+1) : ℕ) := by
        rw [← pow_succ, ← pow_add (word v), show (23^6+1)+(23^6*23^6-(23^6+1) : ℕ)
          = 23^6*23^6 by decide]
      _ = 0 := by rw [hm, zero_mul]
  have hv : ∀ i, (23:ℤ) ∣ v i := by
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [← atIndex, hz]; rfl
  rw [corr]
  apply dvd_sum
  intro i _
  rw [add_zero]
  exact mul_dvd_mul (hv i) (hv i)

def delta (i : C) : ℤ := if i = 0 then 1 else 0

theorem orthogonal (u v : C → ℤ) (hu : ∀ i, u (-i) = -u i) (hv : ∀ i, v (-i) = v i)
    (s : C) : corr (fun i => u i + v i) s = corr u s + corr v s := by
  have cancel : ∑ i, u i * v (i+s) = - ∑ i, v i * u (i+s) := by
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv ((Equiv.addRight s).trans (Equiv.neg C)) _ _ ?_
    intro i
    change u i * v (i+s) = -(v (-(i+s)) * u (-(i+s)+s))
    rw [hv, show -(i+s)+s = -i by rw [neg_add, add_assoc, neg_add_cancel, add_zero], hu]
    ring
  simp only [corr, add_mul, mul_add, sum_add_distrib]
  linarith

theorem no667 (z : C → ℤ) (hs : ∑ i, z i = 1)
    (h : ∀ i, corr z i = (if i = 0 then 667 else 0) - 18) : False := by
  let w := fun i => z i - 5
  have e (s : C) : corr w s = (if s = 0 then 667 else 0) + 897 := by
    have shift : (∑ i, z (i+s)) = 1 := (Equiv.sum_comp (Equiv.addRight s) z).trans hs
    have k := h s
    simp only [corr] at k
    simp only [w, corr, sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, hs, shift,
      sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
    linarith
  have bad := twice w (fun s => by rw [e]; split <;> decide)
  rw [e] at bad
  exact (by decide : ¬ (529:ℤ) ∣ (if (0:C) = 0 then 667 else 0) + 897) bad

theorem incompatible (x y : C → ℤ) (hx : ∑ i, x i = 1) (hy : ∑ i, y i = 1)
    (h : ∀ i, corr x i + corr y i = (if i = 0 then 668 else 0) - 18)
    (fx : ∀ i, x (-i) - delta (-i) = -(x i - delta i))
    (fy : ∀ i, y (-i) = y i) : False := by
  let u := fun i => x i - delta i
  have hu : ∀ i, u (-i) = -u i := fx
  have he : ∀ i, delta (-i) = delta i := by simp [delta]
  have hd : (∑ i, delta i) = 1 := by simp [delta]
  have hc (s : C) : corr delta s = delta s := by
    rw [corr, sum_eq_single (0:C)]
    · simp [delta]
    · intro j _ hj
      simp [delta, hj]
    · simp
  apply no667 (fun i => u i + y i)
  · simp only [u, sum_add_distrib, sum_sub_distrib, hx, hy, hd]; decide
  intro i
  have z := orthogonal u delta hu he i
  have eq : (fun j => u j + delta j) = x := by funext j; simp [u]
  rw [eq, hc] at z
  rw [orthogonal u y hu fy]
  have g := h i
  simp only [delta] at z
  by_cases c : i = 0 <;> simp only [c, if_true, if_false] at * <;> linarith

theorem shift (x : C → ℤ) (t s : C) :
    corr (fun i => x (i+t)) s = corr x s := by
  unfold corr
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ ?_
  intro i
  change x (i+t) * x (i+s+t) = x (i+t) * x (i+t+s)
  rw [add_right_comm i s t]

theorem noPair {a b : ZMod 333 → ℤ} (h : IsPair a b) (r t : C)
    (fx : ∀ i, project p37 a (-i+r) - delta (-i) = -(project p37 a (i+r) - delta i))
    (fy : ∀ i, project p37 b (-i+t) = project p37 b (i+t)) : False := by
  apply incompatible (fun i => project p37 a (i+r)) (fun i => project p37 b (i+t))
    _ _ _ fx fy
  · exact (Equiv.sum_comp (Equiv.addRight r) (project p37 a)).trans
      ((project_sum p37 a).trans h.2.1)
  · exact (Equiv.sum_comp (Equiv.addRight t) (project p37 b)).trans
      ((project_sum p37 b).trans h.2.2.1)
  intro i
  rw [shift, shift]
  exact compression h p37 9 (fibers p37 onto37 9 (by simp [ZMod.card])) i

variable {G D : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup D] [DecidableEq D]

def At (v : G → ℤ) (r : G) : Prop :=
  ∀ i, v (i+r) + v (-i+r) = if i=0 then 2 else 0

omit [DecidableEq G] in
theorem shiftProject (π : G →+ D) (v : G → ℤ) (r : G) (i : D) :
    project π (fun j => v (j+r)) i = project π v (i+π r) := by
  unfold project
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ ?_
  intro j
  simp

theorem preserve (π : G →+ D) {v : G → ℤ} {r : G}
    (h : At v r) : At (project π v) (π r) := by
  intro i
  rw [← shiftProject, ← shiftProject]
  have e : project π (fun j => v (j+r)) (-i) =
      project π (fun j => v (-j+r)) i := by
    unfold project
    refine Fintype.sum_equiv (Equiv.neg G) _ _ ?_
    intro j
    simp [neg_eq_iff_eq_neg]
  rw [e, ← proj_add]
  have f : (fun j => v (j+r)+v (-j+r)) = fun j => if j=0 then 2 else 0 :=
    funext h
  rw [f, project, sum_eq_single (0:G)]
  · simp [eq_comm]
  · intro j _ hj
    simp [hj]
  · simp

theorem noReversing {a b : UnitIndex → ℤ} (h : IsPair a b) (r : UnitIndex)
    (ha : At a r) {u : UnitIndex} (hu : IsUnit u) (e : cut37 u = -1)
    (hb : Multiplier b u) : False := by
  have hx := preserve p37 ha
  have hy := projFixed cut37 hu ((center_equiv hu h.2.2.1).mp hb)
  rw [e] at hy
  apply noPair h (p37 r) (p37 (center b))
  · intro i
    have z := hx i
    by_cases c : i=0 <;> simp [delta, c] at * <;> linarith
  · intro i
    rw [← shiftProject, ← shiftProject]
    have z := hy i
    rw [neg_one_mul] at z
    exact z

end Legendre.Skew
