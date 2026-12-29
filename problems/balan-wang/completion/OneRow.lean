import ProjectionBase

/-! Soundness of real one-row completion certificates.

Here t is the squared singular value threshold. A leaf supplies a finite
nonempty family of tests with lower bounds on their widths. Signs are
encoded by the choice of the null vectors u. The branch theorem discharges
a sign choice and the root theorem uses global reversal. The arithmetic
reader is separate from these real statements.
-/
noncomputable section
open Finset
namespace CriticalFrames.Geometry.OneRow

variable {n m k : ℕ} {A : ArrayR n m} {t : ℝ} {x u v : Vec m} {S : Sites n}

def Above (A : ArrayR n m) (t : ℝ) (x : Vec m) : Prop :=
  ∀ S : Sites n, S.card + 1 = m → ∀ v : Vec m, v ≠ 0 →
    t * sq v < (∑ i ∈ S, ip (A i) v ^ 2) + ip x v ^ 2

def Width (A : ArrayR n m) (t : ℝ) (S : Sites n) (v : Vec m) : ℝ :=
  t * sq v - ∑ i ∈ S, ip (A i) v ^ 2

def Excludes (A : ArrayR n m) (t : ℝ) (P : Vec m → Prop) : Prop :=
  ∀ x, sq x ≤ 1 → P x → ¬ Above A t x

theorem oriented (ht : 0 ≤ t) (h : Above A t x)
    (hS : S.card+1 = m) (hu : Null A S u)
    (hx : 0 < ip x u) (hv : 0 < ip u v) (hq : 0 < Width A t S v) :
    0 < ip x v := by
  by_contra! hn
  let c := -(ip x v) / ip x u
  have hc : 0 ≤ c := div_nonneg (neg_nonneg.mpr hn) hx.le
  have e : c * ip x u = -ip x v := div_mul_cancel₀ _ hx.ne'
  let y := v + c • u
  have hy : ip x y = 0 := by
    rw [show y = v + c • u from rfl, ip_add, ip_smul, e, add_neg_cancel]
  have large : sq v ≤ sq y := by
    have exp : sq y = sq v + 2*c*ip u v + c^2*sq u := by
      simp only [y,sq,add_ip,ip_add,smul_ip,ip_smul,ip_comm v u]
      ring
    rw [exp]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hc) hv.le))
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_ge _)))
  have nz : y ≠ 0 := by
    have vz : v ≠ 0 := by
      rintro rfl
      simp at hv
    have pos := (sq_pos vz).trans_le large
    intro hyz
    rw [hyz, sq_zero] at pos
    exact lt_irrefl _ pos
  have same : (∑ i ∈ S, ip (A i) y ^ 2) = ∑ i ∈ S, ip (A i) v ^ 2 := by
    refine sum_congr rfl ?_
    intro i hi
    simp [y,hu i hi]
  have test := h S hS y nz
  rw [hy,same] at test
  unfold Width at hq
  linarith [mul_le_mul_of_nonneg_left large ht]

theorem leaf (ht : 0 ≤ t) (hk : 0 < k) (P : Vec m → Prop)
    (s : Fin k → Sites n) (u v : Fin k → Vec m) (b : Fin k → ℝ)
    (size : ∀ j, (s j).card+1 = m)
    (null : ∀ j, Null A (s j) (u j))
    (signs : ∀ x, P x → ∀ j, 0 < ip x (u j))
    (side : ∀ j, 0 < ip (u j) (v j))
    (pos : ∀ j, 0 < Width A t (s j) (v j))
    (bn : ∀ j, 0 ≤ b j)
    (lower : ∀ j, b j ^ 2 ≤ Width A t (s j) (v j))
    (cancel : sq (∑ j, v j) ≤ (∑ j, b j) ^ 2) :
    Excludes A t P := by
  intro x norm path h
  have cut : ∀ j, b j < ip x (v j) := by
    intro j
    have hp := oriented ht h (size j) (null j) (signs x path j) (side j) (pos j)
    have nz : v j ≠ 0 := by
      intro e
      simp [e] at hp
    have test := h (s j) (size j) (v j) nz
    have small := lower j
    unfold Width at small
    by_contra! he
    linarith [pow_le_pow_left₀ hp.le he 2]
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩, mem_univ _⟩
  have total : (∑ j, b j) < ip x (∑ j, v j) := by
    rw [ip_sum]
    exact sum_lt_sum_of_nonempty hne (fun j _ => cut j)
  have cs := ip_sq x (∑ j, v j)
  have hn := mul_le_mul_of_nonneg_right norm (sq_ge (∑ j, v j))
  have good : 0 ≤ ∑ j, b j := sum_nonneg (fun j _ => bn j)
  have sqLt := pow_lt_pow_left₀ total good (by decide : (2:ℕ) ≠ 0)
  linarith

theorem transverse (ht : 0 ≤ t) (h : Above A t x)
    (hs : S.card + 1 = m) (hu : Null A S u) (hn : u ≠ 0) :
    ip x u ≠ 0 := by
  intro zero
  have test := h S hs u hn
  rw [sum_eq_zero (fun i hi => by rw [hu i hi]; norm_num), zero] at test
  linarith [mul_nonneg ht (sq_ge u)]

theorem branch (ht : 0 ≤ t) (P : Vec m → Prop)
    (hs : S.card + 1 = m) (hu : Null A S u) (hn : u ≠ 0)
    (left : Excludes A t (fun x => P x ∧ ip x u < 0))
    (right : Excludes A t (fun x => P x ∧ 0 < ip x u)) :
    Excludes A t P := by
  intro x norm path h
  rcases lt_or_gt_of_ne (transverse ht h hs hu hn) with a | a
  · exact left x norm ⟨path,a⟩ h
  · exact right x norm ⟨path,a⟩ h

theorem root (ht : 0 ≤ t) (hs : S.card + 1 = m) (hu : Null A S u)
    (hn : u ≠ 0) (one : Excludes A t (fun x => 0 < ip x u)) :
    ∀ x, sq x ≤ 1 → ¬ Above A t x := by
  intro x hnorm h
  rcases lt_or_gt_of_ne (transverse ht h hs hu hn) with a | a
  · have rev : Above A t ((-1:ℝ) • x) := by
      intro T size w nz
      rw [smul_ip]
      simpa using h T size w nz
    have hr : sq ((-1:ℝ) • x) ≤ 1 := by rw [sq_smul]; simpa using hnorm
    have hp : 0 < ip ((-1:ℝ) • x) u := by rw [smul_ip]; linarith
    exact one _ hr hp rev
  · exact one x hnorm a h

#print axioms oriented
#print axioms leaf
#print axioms transverse
#print axioms branch
#print axioms root

end CriticalFrames.Geometry.OneRow
