import Direct.SectionFitLeaves
import Direct.SectionFitIncreasing
import Direct.FitFieldExist

/-!
# Fitting an ordinary tree from short descriptions of faces

The decoder may depend on previous observations. A single choice of
centers works for every decoder and every target with the leaf bound.
The table counts concern the fit after decoding. For increasing targets,
the certificate cache also serves any earlier membership requests.
-/

open Finset UniformBarrier
namespace Direct.Section.Fit
open Direct.Fit Repetition Repetition.Cut Repetition.Prune

variable {I : Type} [Fintype I] [LinearOrder I] {n s d B : ℕ} {η δ ε : ℚ}
    {W : Fin n → Input I} {E : Finset (Input I)}

omit [Fintype I] [LinearOrder I] in
private theorem estimation {t : DT I} (size : t.leaves ≤ s) (η : ℚ) :
    (s : ℚ) * (η / s) = η := by
  have pos : 0 < (s : ℚ) := Nat.cast_pos.mpr ((Optimize.leaves_pos t).trans_le size)
  rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ pos.ne']

/-- Only the successor actually visited on each nonexceptional path
needs a description. The optimizer still tests both children for presence.
The argument `t` supplies labels through membership queries alone. -/
theorem binary (reg : Regular W (η / s)) (read : List Bool → Face I)
    (t : DT I) (fr : Fresh t blank) (size : t.leaves ≤ s)
    (small : (E.card : ℚ) / Fintype.card (Input I) ≤ δ)
    (paths : ∀ p G i, Vertex blank t p G i → p.length < d →
      ∀ x, x ∉ E → Fits G x → ∃ w : List Bool, w.length ≤ B ∧ read w = pin G i (x i)) :
    let L := decoded read B
    let o := learn L W d s t.run
    let data := answers (questions L W) t.run
    Fresh o blank ∧ depth o ≤ d ∧ o.leaves ≤ s ∧
    ((univ.filter fun x => t.run x ≠ o.run x).card : ℚ) / Fintype.card (Input I) ≤
      δ + (s : ℚ) / 2^d / 4 + η ∧
    (questions L W).length ≤ 2^(B+1) * n ∧
    entries (faces L) (cost W data) d s ≤ 2^(B+1) * s := by
  have out := learn_bound reg t fr size (decoded_cover paths) small (decoded_bound read B)
  rw [estimation size] at out
  exact out

omit [Fintype I] [LinearOrder I] in
theorem accuracy (hs : 1 ≤ s) (hd : 16 * (s : ℚ) ≤ ε * 2^d) :
    ε/4 + (s : ℚ) / 2^d / 4 + 1 / 2^(d+8) ≤ ε := by
  have le : 16 * (s : ℚ) / 2^d ≤ ε := (div_le_iff₀ (by positivity)).mpr hd
  have lower : 1 / (2 : ℚ)^d ≤ s / (2 : ℚ)^d :=
    div_le_div_of_nonneg_right (Nat.one_le_cast.mpr hs) (by positivity)
  rw [mul_div_assoc] at le
  rw [pow_add, ← div_div]
  linarith only [le, lower, show 0 ≤ 1 / (2 : ℚ)^d by positivity]

/-- Explicit parameters for the membership learner. The sample is chosen
before the decoder, exceptional inputs and comparison tree. -/
theorem deterministic (I : Type) [Fintype I] [LinearOrder I]
    (hs : 1 ≤ s) (hd : 16 * (s : ℚ) ≤ ε * 2^d) :
    let σ : ℚ := 1 / 2^(d+8) / s
    ∃ n : ℕ, 0 < n ∧ (n : ℚ) ≤ (2 * max 1 ((Fintype.card I : ℚ) / σ))^2 ∧
      ∃ W : Fin n → Input I, Regular W σ ∧
      ∀ (B : ℕ) (read : List Bool → Face I) (E : Finset (Input I)) (t : DT I),
        Fresh t blank → t.leaves ≤ s → (E.card : ℚ) / Fintype.card (Input I) ≤ ε/4 →
        (∀ p G i, Vertex blank t p G i → p.length < d →
          ∀ x, x ∉ E → Fits G x →
            ∃ w : List Bool, w.length ≤ B ∧ read w = pin G i (x i)) →
        let L := decoded read B
        let o := learn L W d s t.run
        let data := answers (questions L W) t.run
        Fresh o blank ∧ depth o ≤ d ∧ o.leaves ≤ s ∧
        ((univ.filter fun x => t.run x ≠ o.run x).card : ℚ) / Fintype.card (Input I) ≤ ε ∧
        (questions L W).length ≤ 2^(B+1) * n ∧
        entries (faces L) (cost W data) d s ≤ 2^(B+1) * s := by
  have pos : 0 < (s : ℚ) := Nat.cast_pos.mpr hs
  obtain ⟨n, hn, count, W, reg⟩ := exists_regular_sample I
    (show 0 < (1 : ℚ) / 2^(d+8) / s by positivity)
  refine ⟨n, hn, count, W, reg, ?_⟩
  intro B read E t fr size small paths
  obtain ⟨fresh, short, leaves, err, work⟩ := binary reg read t fr size small paths
  exact ⟨fresh, short, leaves, err.trans (accuracy hs hd), work⟩

/-- The same sample size suffices if only the last face of each
truncated path has a description. The extra factor in the search is
the cost of trying all subsets of the decoded pins. -/
theorem deterministic_endpoints (I : Type) [Fintype I] [LinearOrder I]
    (hs : 1 ≤ s) (hd : 16 * (s : ℚ) ≤ ε * 2^d) :
    let σ : ℚ := 1 / 2^(d+8) / s
    ∃ n : ℕ, 0 < n ∧ (n : ℚ) ≤ (2 * max 1 ((Fintype.card I : ℚ) / σ))^2 ∧
      ∃ W : Fin n → Input I, Regular W σ ∧
      ∀ (B : ℕ) (read : List Bool → Face I) (E : Finset (Input I)) (t : DT I),
        Fresh t blank → t.leaves ≤ s → (E.card : ℚ) / Fintype.card (Input I) ≤ ε/4 →
        (∀ x, x ∉ E → ∃ w : List Bool, w.length ≤ B ∧ read w = terminal blank t d x) →
        let L := expand d (decoded read B)
        let o := learn L W d s t.run
        let data := answers (questions L W) t.run
        Fresh o blank ∧ depth o ≤ d ∧ o.leaves ≤ s ∧
        ((univ.filter fun x => t.run x ≠ o.run x).card : ℚ) / Fintype.card (Input I) ≤ ε ∧
        (questions L W).length ≤ 2^(B+1+d) * n ∧
        entries (faces L) (cost W data) d s ≤ 2^(B+1+d) * s := by
  obtain ⟨n, hn, count, W, reg, _⟩ := deterministic I hs hd
  refine ⟨n, hn, count, W, reg, ?_⟩
  intro B read E t fr size small paths
  obtain ⟨fresh, short, leaves, err, work⟩ := endpoints reg read t fr size small paths
  rw [estimation size] at err
  exact ⟨fresh, short, leaves, err.trans (accuracy hs hd), work⟩

/-- With the increasing-target promise the log of real queries, including
arbitrary earlier requests, has length at most (number of bits + 1) times s.
Only membership access to f is used. The exact tree is existential. -/
theorem increasing (I : Type) [Fintype I] [LinearOrder I]
    (hs : 1 ≤ s) (hd : 16 * (s : ℚ) ≤ ε * 2^d) :
    let σ : ℚ := 1 / 2^(d+8) / s
    ∃ n : ℕ, 0 < n ∧ (n : ℚ) ≤ (2 * max 1 ((Fintype.card I : ℚ) / σ))^2 ∧
      ∃ W : Fin n → Input I, Regular W σ ∧
      ∀ (B : ℕ) (read : List Bool → Face I) (earlier : List (Input I))
        (f : Input I → Bool), Monotone f →
        (∃ (t : DT I) (E : Finset (Input I)), t.run = f ∧ Fresh t blank ∧ t.leaves ≤ s ∧
          (E.card : ℚ) / Fintype.card (Input I) ≤ ε/4 ∧
          ∀ p G i, Vertex blank t p G i → p.length < d →
            ∀ x, x ∉ E → Fits G x →
              ∃ w : List Bool, w.length ≤ B ∧ read w = pin G i (x i)) →
        let L := decoded read B
        let out := cached L W d s earlier f
        let data := answers (questions L W) f
        Fresh out.1 blank ∧ depth out.1 ≤ d ∧ out.1.leaves ≤ s ∧
        ((univ.filter fun x => f x ≠ out.1.run x).card : ℚ) / Fintype.card (Input I) ≤ ε ∧
        out.2.length ≤ (Fintype.card I + 1) * s ∧
        entries (faces L) (cost W data) d s ≤ 2^(B+1) * s := by
  obtain ⟨n, hn, count, W, reg, all⟩ := deterministic I hs hd
  refine ⟨n, hn, count, W, reg, ?_⟩
  rintro B read earlier f up ⟨t, E, rfl, fr, size, small, paths⟩
  obtain ⟨fresh, short, leaves, err, _, cells⟩ := all B read E t fr size small paths
  dsimp only
  rw [cached_eq up]
  exact ⟨fresh, short, leaves, err, cached_calls t up size _ W d s earlier, cells⟩

end Direct.Section.Fit
