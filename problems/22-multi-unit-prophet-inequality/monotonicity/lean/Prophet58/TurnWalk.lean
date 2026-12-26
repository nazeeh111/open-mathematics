import Prophet58.TurnMinor
import Prophet58.TurnSupply
import Prophet58.Information

/-! The terminal price changes only when the two slots survive all
interior decisions. The bound applies before selecting any seed. -/
namespace Prophet58.Turn
noncomputable section
open Band MeasureTheory
set_option maxHeartbeats 1000000

variable {m p d e z n a b x y j : ℕ} {xs ys ts : List Tile} {v : Tile}

def late : Tree → ℝ
  | .full _ => 0
  | .forced j _ => if j=2 then 1 else 0
  | .step p _ _ s t => mix p (late s) (late t)

def Bound (m d e : ℕ) (ts : List Tile) (j b : ℕ) (x : ℝ) :=
  ∀ {t : Tree} {J : Functional}, Fits j b t → Allocated m t J →
    J (minor d ts) + bias d e * late t ≤ x

theorem minor_avg (P : Label) (d : ℕ) (ts : List Tile) :
    P.avg (minor d ts) ≤ real d := by
  have h := integral_mono (P.finite (minor_cont d ts))
    (integrable_const (μ := P.μ) (real d)) (minor_end ts d)
  simpa [Label.avg] using h

theorem slot (P : Label) (d : ℕ) (hv : v ∈ ts) :
    P.avg (minor d ts) ≤ real v.top - mix P.rate (real v.take) (real v.skip) := by
  let s := real v.top-real v.take
  let r := real v.top-real v.skip
  have c : Continuous (fun x => mix x s r) := by unfold mix;fun_prop
  have h (q : ℝ) : minor d ts q ≤ mix q s r := by
    apply (minor_line hv d q).trans
    unfold line plane mix s r
    linarith only [real_nonneg v.cut]
  refine le_trans (integral_mono (P.finite (minor_cont d ts)) (P.finite c) h)
    (le_of_eq ?_)
  change P.avg (fun q => mix q s r) = _
  rw [avg_mix]
  unfold mix s r
  ring

theorem empty (m d e b : ℕ) (ts : List Tile) : Bound m d e ts 0 b (real 0) := by
  intro t J h u
  cases h
  cases u
  simp [late,real_zero]

theorem leaf (m d e : ℕ) (ts : List Tile) :
    Bound m d e ts 1 0 (real d) ∧ Bound m d e ts 2 0 (real e) := by
  constructor
  · intro t J h u
    cases h
    cases u with
    | forced _ P _ =>
      simpa [late,bias] using minor_avg P d ts
  · intro t J h u
    cases h
    cases u with
    | forced _ P _ =>
      norm_num [late,bias]
      linarith only [minor_avg P d ts]

theorem step (hv : v ∈ ts)
    (ls : Bound m d e ts j (b+1) (real v.take))
    (rs : Bound m d e ts (j+1) b (real v.skip)) :
    Bound m d e ts (j+1) (b+1) (real v.top) := by
  intro t J h u
  cases h with
  | step _ _ _ h₁ h₂ =>
    cases u with
    | step P _ _ _ a b =>
      have t := mix_mono (rate_range P).1 (rate_range P).2 (ls h₁ a) (rs h₂ b)
      have w := slot P d hv
      rw [join,late]
      unfold mix at t w ⊢
      linarith only [t,w]

theorem table {r₀ : ℕ} (h : path m p d e z n a b x y xs ys = true)
    (ax : ∀ v ∈ xs, v ∈ ts) (ay : ∀ w ∈ ys, w ∈ ts) :
    Bound r₀ d e ts 1 n (real x) ∧ Bound r₀ d e ts 2 n (real y) := by
  refine path_induction (motive := fun n _ _ x y xs ys =>
    (∀ v ∈ xs, v ∈ ts) → (∀ w ∈ ys, w ∈ ts) →
    Bound r₀ d e ts 1 n (real x) ∧ Bound r₀ d e ts 2 n (real y)) ?_ ?_ h ax ay
  · intro _ _ _ _ _ _ _
    exact leaf r₀ d e ts
  · intro n a b v w xs ys _ _ hv hw _ _ _ _ ih ax ay
    obtain ⟨l,r⟩ := ih (fun v h => ax v (List.mem_cons_of_mem _ h))
      (fun w h => ay w (List.mem_cons_of_mem _ h))
    have one : Bound r₀ d e ts 1 (n+1) (real v.top) :=
      step (j:=0) (ax _ List.mem_cons_self) (by rw [hv];exact empty r₀ d e (n+1) ts) l
    exact ⟨one,step (j:=1) (ay _ List.mem_cons_self) (by rw [hw];exact one) r⟩

end
end Prophet58.Turn
