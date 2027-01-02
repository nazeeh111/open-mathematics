import Direct.SectionFitCache
import Direct.SectionFitApprox

/-!
# Serving the membership transcript from certificates

The cache is optional and requires an increasing target. The argument
`earlier` is a list of other requests in reverse chronological order.
The same query bound includes these requests as well as the fit.
-/

open UniformBarrier
namespace Direct.Section.Fit
open Direct.Fit Repetition.Cut Repetition.Prune

variable {I : Type} [Fintype I] [LinearOrder I] {n s d k : ℕ} {σ δ : ℚ}
    {L : List (Face I)} {W : Fin n → Input I} {E : Finset (Input I)}
    {f : Input I → Bool}

theorem cached_answers (up : Monotone f) (qs earlier : List (Input I)) :
    let K := Cache.prepare f (qs ++ earlier)
    answers qs (Cache.value K) = answers qs f := by
  obtain ⟨ok, hit⟩ := Cache.prepare_spec up (qs ++ earlier)
  apply List.map_congr_left
  intro x mem
  exact congrArg (fun b => (x, b)) (ok.correct up (hit x (List.mem_append_left earlier mem)))

/-- The tree and the log of actual calls to the membership oracle. -/
def cached (L : List (Face I)) (W : Fin n → Input I) (d k : ℕ)
    (earlier : List (Input I)) (f : Input I → Bool) : DT I × List (Input I) :=
  let qs := questions L W
  let K := Cache.prepare f (qs ++ earlier)
  (fit L W (answers qs (Cache.value K)) d k, K.calls)

theorem cached_eq (up : Monotone f) (L : List (Face I)) (W : Fin n → Input I)
    (d k : ℕ) (earlier : List (Input I)) :
    (cached L W d k earlier f).1 = learn L W d k f :=
  congrArg (fun data => fit L W data d k) (cached_answers up (questions L W) earlier)

theorem cached_congr (g : Input I → Bool) (earlier : List (Input I))
    (agree : ∀ x ∈ (cached L W d k earlier f).2, f x = g x) :
    cached L W d k earlier f = cached L W d k earlier g := by
  have eq := Cache.prepare_congr (f := f) g (questions L W ++ earlier) agree
  unfold cached
  dsimp only
  rw [eq]

theorem cached_calls (t : DT I) (up : Monotone t.run) (size : t.leaves ≤ s)
    (L : List (Face I)) (W : Fin n → Input I) (d k : ℕ) (earlier : List (Input I)) :
    (cached L W d k earlier t.run).2.length ≤ (Fintype.card I + 1) * s :=
  ((Cache.prepare_spec up (questions L W ++ earlier)).1.limit t).trans
    (Nat.mul_le_mul_left _ size)

/-- The bound on the log length is independent of the number of decoded faces.
The fit and the uncached fit build the same ordinary tree. -/
theorem cached_bound (reg : Regular W σ) (t : DT I) (up : Monotone t.run)
    (fr : Fresh t blank) (size : t.leaves ≤ s) (cover : Covers (faces L) E blank t d)
    (small : (E.card : ℚ) / Fintype.card (Input I) ≤ δ) (earlier : List (Input I)) :
    let out := cached L W d s earlier t.run
    Fresh out.1 blank ∧ depth out.1 ≤ d ∧ out.1.leaves ≤ s ∧
    dist t.run out.1.run ≤ δ + (s : ℚ) / 2^d / 4 + s * σ ∧
    out.2.length ≤ (Fintype.card I + 1) * s := by
  obtain ⟨fresh, dep, cap, err, _⟩ := learn_bound reg t fr size cover small le_rfl
  rw [← dist_card] at err
  dsimp only
  rw [cached_eq up]
  exact ⟨fresh, dep, cap, err, cached_calls t up size L W d s earlier⟩

/-- A separate comparison budget changes the fitted tree but leaves the
membership bound tied to the size of the exact target tree. -/
theorem cached_approximate (reg : Regular W σ) (t : DT I) (up : Monotone t.run)
    (size : t.leaves ≤ s) (u : DT I) (fr : Fresh u blank) (dep : depth u ≤ d)
    (cap : u.leaves ≤ k)
    (pass : Supported (fun G i => allow (faces L) G i = true) blank u)
    (close : dist t.run u.run ≤ δ) (earlier : List (Input I)) :
    let out := cached L W d k earlier t.run
    Fresh out.1 blank ∧ depth out.1 ≤ d ∧ out.1.leaves ≤ k ∧
    dist t.run out.1.run ≤ δ + 2 * (s * σ) ∧
    out.2.length ≤ (Fintype.card I + 1) * s := by
  obtain ⟨fresh, short, leaves, err⟩ := approximate reg t size u fr dep cap pass close
  dsimp only
  rw [cached_eq up]
  exact ⟨fresh, short, leaves, err, cached_calls t up size L W d k earlier⟩

end Direct.Section.Fit
