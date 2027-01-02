import Direct.SectionSkipFit
import Direct.SectionSkipSelect

/-!
# From a catalog of switches to the fitted ordinary tree

Use one threshold for all stages, with a denominator that stays positive
even for a constant logical rule. The input size controls the estimation
tolerance. The larger expansion budget is available to the fit.
-/

open Finset UniformBarrier
namespace Direct.Section.Skip
open Direct.Fit Repetition.Cut Repetition.Prune

variable {q b n s Δ m : ℕ} {ε : ℚ}

def threshold (d : ℕ) (ε : ℚ) := ε / (2 * ((d : ℚ) + 1))
def precision (s : ℕ) (ε : ℚ) := ε / (8 * ((s : ℚ) + 1))

theorem threshold_pos (d : ℕ) (pos : 0 < ε) : 0 < threshold d ε := by
  unfold threshold
  positivity

theorem precision_pos (s : ℕ) (pos : 0 < ε) : 0 < precision s ε := by
  unfold precision
  positivity

theorem tolerances (pos : 0 < ε) (q b s : ℕ) :
    q * (b * threshold (q*b) ε / 2) + 2 * (s * precision s ε) ≤ ε/2 := by
  have small : ((q*b : ℕ) : ℚ) * threshold (q*b) ε ≤ ε/2 := by
    rw [threshold, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [pos]
  have fees : (s : ℚ) * precision s ε ≤ ε/8 := by
    rw [precision, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [pos]
  rw [Nat.cast_mul] at small
  linarith only [small, fees]

variable {I J : Type} {H : Input J → Bool} {G : J → Input I → Bool} {B : J → Finset I}
    {f : Input I → Bool}

theorem composite_mono (comp : ∀ x, f x = H (fun k => G k x))
    (up : Monotone H) (gatesUp : ∀ j, Monotone (G j)) : Monotone f := by
  intro x y le
  rw [comp, comp]
  exact up fun j => gatesUp j le

variable [LinearOrder I] [Fintype I] {W : Fin n → Input I} {data : Face I → List (Finset I)}

/-- All data-dependent choices enter through the lists of supports
on real faces. The final arguments are the earlier membership requests
for obtaining the lists and the target oracle itself. -/
def train (data : Face I → List (Finset I)) (W : Fin n → Input I)
    (q b Δ : ℕ) (earlier : List (Input I)) (f : Input I → Bool) :
    DT I × List (Input I) :=
  Fit.cached (table (batchMenu data b (Δ+1)) q blank) W (q*b) (2^(q*b)) earlier f

def Accurate (f : Input I → Bool) (d s : ℕ) (ε : ℚ) (out : DT I × List (Input I)) : Prop :=
  Fresh out.1 blank ∧ depth out.1 ≤ d ∧ out.1.leaves ≤ 2^d ∧
    dist f out.1.run ≤ ε/2 ∧ out.2.length ≤ (Fintype.card I + 1) * s

/-- Counts for all the fitted faces. They exclude the cost of generating
the lists on those faces. -/
theorem train_counts (size : ∀ F, (data F).length ≤ m) (W : Fin n → Input I)
    (q b Δ : ℕ) (f : Input I → Bool) :
    let L := table (batchMenu data b (Δ+1)) q blank
    let M := ((m+1)^(Δ+1) * 2^((Δ+1)*b) * 3^b + 1)^q + 1
    let ans := Fit.answers (Fit.questions L W) f
    (Fit.questions L W).length ≤ M * n ∧
    Fit.entries (Fit.faces L) (Fit.cost W ans) (q*b) (2^(q*b)) ≤ M * 2^(q*b) :=
  fit_counts (menu := batchMenu data b (Δ+1)) (fun A => batches_length (size A) b (Δ+1))
    (fun _ _ h => batches_width h) q W f

variable [DecidableEq J] [Fintype J]

/-- The only learning hypothesis on the lists is their local coverage
of visible switches after exterior overwrites. -/
theorem train_bound (pos : 0 < ε) (reg : Regular W (precision s ε)) (raw : DT I)
    (size : raw.leaves ≤ s) (uses : Uses B G) (force : Forces B G)
    (width : ∀ j, (B j).card ≤ b) (degree : ∀ j, (neighbors B j).card ≤ Δ)
    (comp : ∀ x, raw.run x = H (fun k => G k x)) (up : Monotone H)
    (gatesUp : ∀ j, Monotone (G j)) (t : DT J) (tree : t.run = H) (dep : depth t ≤ q)
    (lists : Catalogues data raw.run b (Δ*b) (recordRate Δ (threshold (q*b) ε)))
    (earlier : List (Input I)) :
    Accurate raw.run (q*b) s ε (train data W q b Δ earlier raw.run) := by
  have mono := composite_mono comp up gatesUp
  have rate := threshold_pos (q*b) pos
  have select := lists.selects uses force width degree comp up rate
  have same (x : Input I) : t.run (fun j => G j x) = raw.run x := by rw [tree, comp]
  obtain ⟨fr, short, cap, err, calls⟩ := cached_batches reg raw mono size uses rate.le
    width select (untouched_blank B G) t dep same earlier
  exact ⟨fr, short, cap, err.trans (tolerances pos q b s), calls⟩

end Direct.Section.Skip
