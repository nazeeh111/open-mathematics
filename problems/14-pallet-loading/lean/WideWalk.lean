import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The charge in Lemma 4.1 of Several windings and exact widths in
pallet loading. The inputs are lifted walks. The reduction of a packing
to these walks, and the packing constructions, are separate written proofs. -/
namespace PalletLoading.Wide
open scoped Classical

/-- The charge proof only needs the indicated inequalities. -/
structure Data where
  z : ℤ
  T : ℤ
  L : ℤ
  tau : ℤ
  y : ℤ
  kappa : ℤ
  gamma : ℤ
  three : 3 ≤ T
  large : T ≤ z
  positive : 0 < tau
  part : 0 < y
  below : y < L

namespace Data

variable (p : Data)

def a := p.z * p.L + p.tau
def b := p.kappa * p.a + p.L
def D := p.gamma * p.a + p.T * p.L - p.y
def P := p.a - p.T * p.L + p.y

def Z (i t : ℤ) := (p.T-i)*p.L - p.y + t

def Band (start size offset : ℤ) :=
  ∃ q : ℤ, start ≤ offset + q*p.a ∧ offset + q*p.a < start + size

def Mark (offset : ℤ) :=
  ∃ k : ℤ, 1 ≤ k ∧ k < p.T ∧ p.Band (k*p.L-p.y) p.y offset

def Middle (s offset : ℤ) :=
  p.Band (p.a-p.P-s) (p.P+s) offset

theorem basic : 0 < p.a ∧ 0 < p.L ∧ 0 < p.P ∧ p.L ≤ (p.T-1)*p.L ∧
    (p.T-1)*p.L < p.a := by
  have ht := p.three
  have hz := p.large
  have htau := p.positive
  have hy := p.part
  have hy' := p.below
  have pos : 0 ≤ p.L := by omega
  have h := mul_le_mul_of_nonneg_right hz pos
  have h' := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ p.T-1 by omega) pos
  simp only [one_mul] at h'
  unfold P a
  constructor
  · linarith only [h, h', htau, hy, hy']
  constructor
  · omega
  constructor
  · omega
  exact ⟨h', by linarith only [h, htau, hy, hy']⟩

end Data

noncomputable def cost (R : ℤ → Prop) (s : ℤ) : ℤ := if R s then 1 else 0

/-- The indices after p and R are position, turn counter, net signed
unit count, number of joins, and number of charged extra units. -/
inductive Walk (p : Data) (R : ℤ → Prop) : ℤ → ℤ → ℤ → ℤ → ℤ → Prop where
  | start : Walk p R 0 1 0 0 0
  | tile {x i t d c} : Walk p R x i t d c → Walk p R (x+p.a) i t d c
  | advance {x i t d c} : Walk p R x i t d c → Walk p R x (i+1) t d c
  | forward {x i t d c} : Walk p R x i t d c → Walk p R (x+1) i (t+1) (d+1) c
  | backward {x i t d c} : Walk p R x i t d c → Walk p R (x-1) i (t-1) (d+1) c
  | extra {x i t d c s} : Walk p R x i t d c →
      0 ≤ s → s < p.D → x = i*p.b-p.D+s → Walk p R (x+1) i (t+1) d (c+cost R s)

namespace Walk

variable {p : Data} {R : ℤ → Prop} {x i t d c j B u : ℤ}

theorem position (h : Walk p R x i t d c) : ∃ r : ℤ, x = t+r*p.a := by
  induction h with
  | start => exact ⟨0, by ring⟩
  | tile _ ih =>
    obtain ⟨r, eq⟩ := ih
    exact ⟨r+1, by rw [eq]; ring⟩
  | advance _ ih => exact ih
  | forward _ ih | backward _ ih | extra _ _ _ _ ih =>
    obtain ⟨r, eq⟩ := ih
    exact ⟨r, by omega⟩

theorem limits (h : Walk p R x i t d c) :
    1 ≤ i ∧ -d ≤ t ∧ 0 ≤ d ∧ 0 ≤ c := by
  induction h with
  | extra _ _ _ _ ih => unfold cost; split <;> omega
  | _ => omega

/-- The coordinate congruence at an extra unit. -/
theorem lift {s : ℤ} (h : Walk p R x i t d c) (hs : x=i*p.b-p.D+s) :
    ∃ q : ℤ, s+q*p.a=p.Z i t := by
  obtain ⟨r, eq⟩ := position h
  use i*p.kappa-p.gamma-r
  unfold Data.Z
  unfold Data.b Data.D at hs
  linarith only [hs,eq]

theorem endpoint (h : Walk p R (j*p.b-p.D) i t d c)
    (budget : d < p.L-p.y) (form : j-p.T = p.z*B+u)
    (lo : -1 ≤ B) (hi : u < p.z) :
    p.y+u*p.L-B*p.tau ≤ t ∧
    (i=j-1 → p.L-B*p.a ≤ p.Z i t) := by
  obtain ⟨r,eq⟩ := position h
  let w := p.y+u*p.L-B*p.tau
  let n := j*p.kappa-p.gamma-r+B
  have formula : t = w+n*p.a := by
    unfold Data.b Data.D Data.a at eq
    unfold n w Data.a
    linarith only [eq, congrArg (fun a => a*p.L) form]
  have small : w ≤ p.a-(p.L-p.y) := by
    have h1 := mul_le_mul_of_nonneg_right (show u ≤ p.z-1 by omega) p.basic.2.1.le
    have h2 := mul_le_mul_of_nonneg_right lo p.positive.le
    unfold w Data.a
    linarith only [h1,h2]
  have nonneg : 0 ≤ n := by
    by_contra! neg
    have step := mul_le_mul_of_nonneg_right (show n ≤ -1 by omega) p.basic.1.le
    have bnd := (limits h).2.1
    linarith only [step, bnd, budget, small, formula]
  have last : w ≤ t := by
    have hn := mul_nonneg nonneg p.basic.1.le
    omega
  refine ⟨last, ?_⟩
  intro exactIndex
  subst i
  unfold Data.Z Data.a
  unfold w at last
  linarith only [last,congrArg (fun a => a*p.L) form]

def clip (n x : ℤ) := max 0 (min n x)

private theorem pay (h : Walk p R x i t d c)
    (F : ℤ → ℤ → ℤ) (start : F 1 0 ≤ 0)
    (advance : ∀ i t, F (i+1) t ≤ F i t)
    (jump : ∀ i t, F i t ≤ F i (t+1) ∧ F i (t+1) ≤ F i t+1)
    (charged : ∀ (i t s q : ℤ), 1 ≤ i → s+q*p.a = p.Z i t →
      F i t < F i (t+1) → R s) : F i t ≤ d+c := by
  induction h with
  | start => omega
  | tile _ ih => exact ih
  | @advance x i t d c h ih => have := advance i t; omega
  | @forward x i t d c h ih => have := jump i t; omega
  | @backward x i t d c h ih =>
    have r := (jump i (t-1)).1
    rw [sub_add_cancel] at r
    omega
  | @extra x i t d c s path _ _ hs ih =>
    obtain ⟨q,hq⟩ := lift path hs
    have ri := (limits path).1
    have step := jump i t
    by_cases inc : F i t < F i (t+1)
    · rw [cost, if_pos (charged i t s q ri hq inc)]
      omega
    · unfold cost; split <;> omega

theorem shift (p : Data) (i t : ℤ) :
    p.Z (i+1) t = p.Z i t - p.L ∧ p.Z i (t+1) = p.Z i t + 1 := by
  unfold Data.Z
  constructor <;> ring

/-- A unit increase of a clipped staircase pays at its integer levels. -/
private theorem increments (n u : ℤ) :
    clip n u ≤ clip n (u+1) ∧ clip n (u+1) ≤ clip n u + 1 ∧
      (clip n u < clip n (u+1) → 0 ≤ u ∧ u < n) := by
  unfold clip
  omega

private theorem clip_mono {n u v : ℤ} (h : u ≤ v) : clip n u ≤ clip n v := by
  unfold clip
  omega

def base (p : Data) (i t : ℤ) := min t (p.Z i t-(p.L-p.y))

private theorem up_base (p : Data) (i t : ℤ) : base p i (t+1) = base p i t + 1 := by
  unfold base
  rw [(shift p i t).2]
  omega

theorem mainPaid (h : Walk p p.Mark x i t d c) : clip p.y (base p i t) ≤ d+c := by
  have hL := p.basic.2.1
  apply pay h (fun i t => clip p.y (base p i t))
  · unfold clip base
    omega
  · intro i t
    apply clip_mono
    unfold base
    rw [(shift p i t).1]
    omega
  · intro i t
    rw [up_base]
    exact ⟨(increments p.y (base p i t)).1, (increments p.y (base p i t)).2.1⟩
  · intro i t s q hi coord increase
    rw [up_base] at increase
    have levels := (increments p.y (base p i t)).2.2 increase
    unfold base Data.Z at levels
    unfold Data.Z at coord
    by_cases hl : i < p.T
    · have r := mul_le_mul_of_nonneg_right
        (show (1:ℤ) ≤ p.T-i by omega) hL.le
      rw [one_mul] at r
      exact ⟨p.T-i, by omega, by omega, q, by omega, by omega⟩
    · have r := mul_nonpos_of_nonpos_of_nonneg
        (show p.T-i ≤ 0 by omega) hL.le
      exact ⟨1, le_rfl, by have := p.three; omega, q,
        by rw [one_mul]; omega, by rw [one_mul]; omega⟩

private theorem up_level (x y : ℤ) : x + 1 - y = x - y + 1 := by omega

def shortCredit (p : Data) (i t : ℤ) :=
  clip p.y (p.Z i t-((p.T-1)*p.L-p.y)) +
    clip p.y (p.Z i t-(p.a+p.L-p.y))

theorem shortPaid (h : Walk p p.Mark x i t d c) : shortCredit p i t ≤ d+c := by
  have hy := p.part
  have hL := p.below
  obtain ⟨ha,hLp,hP,hLe,hLt⟩ := p.basic
  apply pay h (shortCredit p)
  · unfold shortCredit clip Data.Z
    omega
  · intro i t
    unfold shortCredit
    rw [(shift p i t).1]
    apply add_le_add <;> apply clip_mono <;> omega
  · intro i t
    unfold shortCredit
    rw [(shift p i t).2, up_level,
      up_level (p.Z i t) (p.a+p.L-p.y)]
    have h1 := increments p.y (p.Z i t-((p.T-1)*p.L-p.y))
    have h2 := increments p.y (p.Z i t-(p.a+p.L-p.y))
    omega
  · intro i t s q hi coord increase
    unfold shortCredit at increase
    rw [(shift p i t).2, up_level,
      up_level (p.Z i t) (p.a+p.L-p.y)] at increase
    have h1 := increments p.y (p.Z i t-((p.T-1)*p.L-p.y))
    have h2 := increments p.y (p.Z i t-(p.a+p.L-p.y))
    have hT := p.three
    by_cases top : p.Z i t < (p.T-1)*p.L
    · exact ⟨p.T-1, by omega, by omega, q, by omega, by omega⟩
    · refine ⟨1, le_rfl, by omega, q-1, ?_, ?_⟩ <;>
        rw [one_mul, sub_mul, one_mul] <;> omega

theorem middlePaid {s : ℤ} (h : Walk p (p.Middle s) x i t d c)
    (hi : s ≤ p.L-p.y) :
    clip (p.P+s) (p.Z i t-(p.a-p.P-s)) ≤ d+c := by
  have hL := p.basic.2.1
  have hy := p.part
  apply pay h (fun i t => clip (p.P+s) (p.Z i t-(p.a-p.P-s)))
  · unfold clip Data.Z Data.P
    rw [sub_mul, one_mul]
    omega
  · intro i t
    rw [(shift p i t).1]
    unfold clip
    omega
  · intro i t
    rw [(shift p i t).2]
    unfold clip
    omega
  · intro i t r q hi coord inc
    rw [(shift p i t).2] at inc
    unfold clip at inc
    exact ⟨q, by omega, by omega⟩

/-- The first count of the lemma, including the charge for short walks. -/
theorem marked (h : Walk p p.Mark (j*p.b-p.D) (j-1) t d c)
    (budget : d < p.L-p.y) (form : j-p.T = p.z*B+u)
    (lo : 0 ≤ u) (hi : u < p.z) : (1-B)*p.y ≤ c+d := by
  have hz : 0 < p.z := by have := p.large; have := p.three; omega
  have hn := limits h
  have hB : -1 ≤ B := by
    by_contra! neg
    have h1 := mul_le_mul_of_nonneg_left (show B ≤ -2 by omega) hz.le
    linarith only [hn.1, form, hi, h1, p.large]
  obtain ⟨last,endZ⟩ := endpoint h budget form hB hi
  have endZ := endZ rfl
  have hy := p.part
  obtain ⟨ha,hLp,hP,hLe,hLt⟩ := p.basic
  by_cases neg : B = -1
  · have h' := shortPaid h
    unfold shortCredit clip at h'
    rw [neg, neg_one_mul] at endZ
    rw [neg, sub_mul, neg_one_mul, one_mul]
    omega
  by_cases zero : B = 0
  · have h' := mainPaid h
    unfold clip base at h'
    rw [zero, zero_mul] at last endZ
    rw [zero, sub_zero, one_mul]
    have := mul_nonneg lo hLp.le
    omega
  have := mul_nonpos_of_nonpos_of_nonneg (show 1-B ≤ 0 by omega) hy.le
  omega

/-- The second count. The proof works for every integer in the closed interval. -/
theorem middle {s : ℤ} (h : Walk p (p.Middle s) (j*p.b-p.D) (j-1) t d c)
    (budget : d < p.L-p.y) (short : j < p.T)
    (hi : s ≤ p.L-p.y) : p.P+s ≤ c+d := by
  have hn := (limits h).1
  have endZ := (endpoint (B := -1) (u := j - p.T + p.z)
    h budget (by ring) le_rfl (by omega)).2 rfl
  rw [neg_one_mul] at endZ
  have h' := middlePaid h hi
  unfold clip at h'
  have := p.basic
  omega

#print axioms marked
#print axioms middle
end Walk
end PalletLoading.Wide
