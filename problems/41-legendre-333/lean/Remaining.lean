import DistinctLags

/-! An exact remaining-lag criterion with no multiplier assumption. -/
namespace Legendre.Remaining
open Finset

abbrev C := ZMod 333

def error (a b : C → ℤ) (s : C) : ℤ :=
  corr a s + corr b s + 2 - if s = 0 then 668 else 0

def axes (s : C) : Prop := cut3 s = 0 ∨ cut37 s = 0

-- The omitted nonzero 37-coordinate is 19 = 2^35 mod 37.
def tests : Finset C :=
  univ.filter fun s => (cut9 s = 1 ∨ cut9 s = 4) ∧ cut37 s ≠ 0 ∧ cut37 s ≠ 19

theorem rev (x : C → ℤ) (s : C) : corr x (-s) = corr x s := by
  calc
    _ = ∑ i, x (i+s) * x (i+s + -s) :=
      (Equiv.sum_comp (Equiv.addRight s) (fun j => x j * x (j + -s))).symm
    _ = corr x s := sum_congr rfl (fun i _ => by simp [mul_comm])

theorem even_error (a b : C → ℤ) (s : C) : error a b (-s) = error a b s := by
  simp only [error, rev, neg_eq_zero]

theorem projected {D : Type} [AddCommGroup D] [DecidableEq D] [Fintype D]
    (π : C →+ D) (m : ℕ)
    (fib : ∀ s, (univ.filter fun i => π i = s).card = m)
    {a b : C → ℤ}
    (short : ∀ s, corr (project π a) s + corr (project π b) s =
       (if s = 0 then 668 else 0) - 2*(m:ℤ)) (s : D) :
    project π (error a b) s = 0 := by
  have p : error a b = fun i => (corr a i + corr b i) +
      ((if i = 0 then (-668:ℤ) else 0) + 2) := by
    funext i
    unfold error
    split <;> ring
  rw [p, proj_add, proj_add, proj_add, ← project_corr, ← project_corr, short]
  by_cases hs : s = 0 <;>
    simp [project, ← sum_filter, fib, hs, Ne.symm] <;> ring

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem crt_zero : ∀ i : C, cut9 i = 0 → cut37 i = 0 → i = 0 := by decide

theorem first (f : C → ℤ)
    (rows : ∀ i, project Nine.π f i = 0) (axis : ∀ i, axes i → f i = 0)
    (small : ∀ i ∈ tests, f i = 0) (s : C)
    (hs : cut9 s = 1 ∨ cut9 s = 4) : f s = 0 := by
  by_cases z : cut37 s = 0
  · exact axis _ (.inr z)
  by_cases t : cut37 s = 19
  · have e := rows (Nine.π s)
    unfold project at e
    rw [sum_eq_single s] at e
    · simpa using e
    · intro i _ ne
      by_cases h : Nine.π i = Nine.π s
      · rw [if_pos h]
        have eq : cut9 i = cut9 s := h
        by_cases v : cut37 i = 0
        · exact axis _ (.inr v)
        apply small
        have v' : cut37 i ≠ 19 := by
          intro j
          apply ne
          exact sub_eq_zero.mp (crt_zero (i-s) (by rw [map_sub, eq, sub_self])
            (by rw [map_sub, j, t, sub_self]))
        exact mem_filter.mpr ⟨mem_univ _, by rw [eq]; exact ⟨hs,v,v'⟩⟩
      · exact if_neg h
    · simp
  exact small s (mem_filter.mpr ⟨mem_univ _,hs,z,t⟩)

theorem cover : ∀ i : C, cut3 i = 0 ∨ cut9 i = 1 ∨ cut9 i = 4 ∨
    cut9 i = 7 ∨ cut9 (-i) = 1 ∨ cut9 (-i) = 4 ∨ cut9 (-i) = 7 := by decide

theorem recover (f : C → ℤ) (sym : ∀ i, f (-i) = f i)
    (rows : ∀ i, project Nine.π f i = 0) (cols : ∀ i, project p111 f i = 0)
    (axis : ∀ i, axes i → f i = 0) (small : ∀ i ∈ tests, f i = 0) :
    ∀ i, f i = 0 := by
  have alt := first f rows axis small
  have seven (s : C) (hs : cut9 s = 7) : f s = 0 := by
    have p := cols (p111 s)
    rw [column_three] at p
    have a : cut9 (s+111) = 1 := by rw [map_add, hs]; decide
    have b : cut9 (s+222) = 4 := by rw [map_add, hs]; decide
    simpa only [alt _ (.inl a), alt _ (.inr b),add_zero] using p
  intro i
  rcases cover i with h|h|h|h|h|h|h
  · exact axis i (.inl h)
  · exact alt i (.inl h)
  · exact alt i (.inr h)
  · exact seven i h
  · exact (sym i).symm.trans (alt _ (.inl h))
  · exact (sym i).symm.trans (alt _ (.inr h))
  · exact (sym i).symm.trans (seven _ h)

/-- The length-nine and length-111 compressions, nonunit lags, and the
specified unit lags suffice in the unrestricted problem. -/
theorem criterion {a b : C → ℤ}
    (sign : ∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1))
    (sa : ∑ i, a i = 1) (sb : ∑ i, b i = 1) :
    IsPair a b ↔
      (∀ s, corr (project Nine.π a) s + corr (project Nine.π b) s =
        (if s = 0 then 668 else 0) - 74) ∧
      (∀ s, corr (project p111 a) s + corr (project p111 b) s =
        (if s = 0 then 668 else 0) - 6) ∧
      (∀ s, axes s → error a b s = 0) ∧ (∀ s ∈ tests, error a b s = 0) := by
  constructor
  · intro h
    have ok (s : C) : error a b s = 0 := by rw [error, pair_corr h s]; ring
    exact ⟨Nine.pair h, exact111 h, fun s _ => ok s, fun s _ => ok s⟩
  rintro ⟨h,k,ax,v⟩
  have l := projected Nine.π 37 (fibers _ Nine.onto 37 (by simp [ZMod.card]))
    (a := a) (b := b) (by norm_num; exact h)
  have r := projected p111 3 (fibers _ onto111 3 (by simp [ZMod.card]))
    (a := a) (b := b) (by norm_num; exact k)
  refine ⟨sign,sa,sb,fun i hi => ?_⟩
  have z := recover _ (even_error a b) l r ax v i
  rw [error, if_neg hi] at z
  omega

theorem count : tests.card = 70 := by decide

end Legendre.Remaining
