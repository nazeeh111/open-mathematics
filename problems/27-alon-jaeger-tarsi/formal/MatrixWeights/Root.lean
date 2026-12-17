import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The real trace root for an odd period

An elementary intermediate value argument suffices. The only analytic
input here is the least upper bound property of the reals.
-/

noncomputable section
namespace AJT.Weights

def tracePair (z : ℝ) : ℕ → ℝ × ℝ
  | 0 => (2,z)
  | n+1 => let p := tracePair z n
           (p.2, z * p.2 - p.1)

def C (z : ℝ) (n : ℕ) := (tracePair z n).1

@[simp] lemma C_zero (z : ℝ) : C z 0 = 2 := rfl
@[simp] lemma C_one (z : ℝ) : C z 1 = z := rfl
lemma step (z : ℝ) (n : ℕ) : C z (n+2) = z * C z (n+1) - C z n := rfl

private def LocalBound (f : ℝ → ℝ) : Prop :=
  ∀ x, ∃ k : ℝ, 0 < k ∧ ∀ y : ℝ, |y-x| ≤ 1 → |f y - f x| ≤ k * |y-x|

private lemma subtract {f g : ℝ → ℝ} (hf : LocalBound f) (hg : LocalBound g) :
    LocalBound (fun x => f x - g x) := by
  intro x
  obtain ⟨u,hu,fu⟩ := hf x
  obtain ⟨v,hv,gv⟩ := hg x
  refine ⟨u+v,add_pos hu hv,?_⟩
  intro y hy
  rw [show f y - g y - (f x - g x) = (f y - f x) - (g y - g x) by ring, add_mul]
  exact (abs_sub _ _).trans (add_le_add (fu y hy) (gv y hy))

private lemma mulX {f : ℝ → ℝ} (hf : LocalBound f) :
    LocalBound (fun x => x * f x) := by
  intro x
  obtain ⟨u,hu,fu⟩ := hf x
  refine ⟨(1 + |x|)*u + |f x|,add_pos_of_pos_of_nonneg
    (mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)) hu) (abs_nonneg _),?_⟩
  intro y hy
  have b : |y| ≤ 1 + |x| := by
    have h := abs_add_le (y-x) x
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add hy le_rfl)
  rw [show y * f y - x * f x = y * (f y - f x) + f x * (y-x) by ring,
    add_mul, mul_assoc]
  have h := abs_add_le (y * (f y - f x)) (f x * (y-x))
  rw [abs_mul, abs_mul] at h
  exact h.trans (add_le_add (mul_le_mul b (fu y hy) (abs_nonneg _)
    ((abs_nonneg _).trans b)) le_rfl)

private lemma boundC (n : ℕ) : LocalBound (fun x => C x n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro x
    exact ⟨1,zero_lt_one,fun y _ => by simp [abs_nonneg]⟩
  | one =>
    intro x
    exact ⟨1,zero_lt_one,fun y _ => by simp⟩
  | more n h j =>
    simp_rw [step]
    exact subtract (mulX j) h

private lemma intermediate {a b : ℝ} (ab : a ≤ b) {f : ℝ → ℝ}
    (hf : LocalBound f) (ha : f a < 0) (hb : 0 < f b) :
    ∃ z : ℝ, a ≤ z ∧ z ≤ b ∧ f z = 0 := by
  let s := {x : ℝ | a ≤ x ∧ x ≤ b ∧ f x ≤ 0}
  have am : a ∈ s := ⟨le_rfl,ab,ha.le⟩
  obtain ⟨z,hz,least⟩ := Real.exists_isLUB (s := s) ⟨_,am⟩ ⟨b,fun _ h => h.2.1⟩
  have az := hz am
  have zb : z ≤ b := least (show b ∈ upperBounds s from fun _ h => h.2.1)
  refine ⟨z,az,zb,?_⟩
  obtain ⟨k,hk,bound⟩ := hf z
  rcases lt_trichotomy (f z) 0 with neg|eq|pos
  · have zlt : z < b := lt_of_le_of_ne zb (by intro e; exact (not_le_of_gt neg) (e.symm ▸ hb.le))
    let d := min (min 1 (b-z)) (-f z / k)
    have dp : 0 < d := lt_min (lt_min zero_lt_one (sub_pos.mpr zlt))
      (div_pos (neg_pos.mpr neg) hk)
    have d1 : d ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have db : d ≤ b-z := (min_le_left _ _).trans (min_le_right _ _)
    have dk : k*d ≤ -f z := by
      rw [mul_comm]
      exact (le_div_iff₀ hk).mp (min_le_right _ _)
    have e : |z+d-z| = d := by rw [add_sub_cancel_left,abs_of_pos dp]
    have t := bound (z+d) (e.symm ▸ d1)
    rw [e] at t
    have t' := (le_abs_self _).trans (t.trans dk)
    have sm : z+d ∈ s := ⟨by linarith,by linarith,by linarith⟩
    exact False.elim ((not_le_of_gt (lt_add_of_pos_right z dp)) (hz sm))
  · exact eq
  · let d := min 1 (f z / k)
    have dp : 0 < d := lt_min zero_lt_one (div_pos pos hk)
    have dk : d ≤ f z / k := min_le_right _ _
    suffices up : z-d ∈ upperBounds s from False.elim ((not_le_of_gt (sub_lt_self z dp)) (least up))
    intro x hx
    by_contra hnot
    have less : z-d < x := lt_of_not_ge hnot
    have small : |x-z| < d := by
      rw [abs_of_nonpos (sub_nonpos.mpr (hz hx))]
      linarith
    have sub : k * |x-z| < f z := by
      rw [mul_comm]
      exact (lt_div_iff₀ hk).mp (small.trans_le dk)
    have t := (bound x (small.le.trans (min_le_left _ _))).trans_lt sub
    have tn := (neg_le_abs (f x - f z)).trans_lt t
    linarith [show f x ≤ 0 from hx.2.2]

theorem root {a b : ℝ} (ab : a ≤ b) (h : ℕ)
    (ha : C a h < C a (h+1)) (hb : C b (h+1) < C b h) :
    ∃ z, a ≤ z ∧ z ≤ b ∧ C z (h+1) = C z h := by
  obtain ⟨z,l,u,r⟩ := intermediate ab (subtract (boundC h) (boundC (h+1)))
    (sub_neg.mpr ha) (sub_pos.mpr hb)
  exact ⟨z,l,u,(sub_eq_zero.mp r).symm⟩


/- For general odd periods we choose the branch whose traces strictly decrease
to the midpoint. The polynomial R_j is half the sum over the symmetric interval,
with initial value 1. We use a first zero among these polynomials. -/
private def R (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => R z i + C z (i+1)

private def leastR (z : ℝ) : ℕ → ℝ
  | 0 => R z 0
  | i+1 => min (leastR z i) (R z (i+1))

private lemma boundMin {f g : ℝ → ℝ} (a : LocalBound f) (b : LocalBound g) :
    LocalBound (fun z => min (f z) (g z)) := by
  intro x
  obtain ⟨k,hk,h⟩ := a x
  obtain ⟨l,hl,t⟩ := b x
  refine ⟨k+l, add_pos hk hl, ?_⟩
  intro y hy
  have ha := abs_le.mp (h y hy)
  have hb := abs_le.mp (t y hy)
  have u := mul_nonneg hk.le (abs_nonneg (y-x))
  have v := mul_nonneg hl.le (abs_nonneg (y-x))
  rw [abs_le,add_mul]
  simp only [min_def]
  split <;> split <;> constructor <;>
    linarith [ha.1,ha.2,hb.1,hb.2]

private lemma boundR (i : ℕ) : LocalBound (fun z => R z i) := by
  induction i with
  | zero => exact fun _ => ⟨1,zero_lt_one,fun _ _ => by simp [R,abs_nonneg]⟩
  | succ i hi =>
    intro x
    obtain ⟨k,hk,h⟩ := hi x
    obtain ⟨l,hl,g⟩ := boundC (i+1) x
    refine ⟨k+l,add_pos hk hl,?_⟩
    intro y hy
    change |R y i + C y (i+1) - (R x i + C x (i+1))| ≤ (k+l)*|y-x|
    rw [show R y i + C y (i+1) - (R x i+C x (i+1)) =
      (R y i-R x i)+(C y (i+1)-C x (i+1)) by ring,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h y hy) (g y hy))

private lemma boundLeast (i : ℕ) : LocalBound (fun z => leastR z i) := by
  induction i with
  | zero => exact boundR 0
  | succ i ih => exact boundMin ih (boundR (i+1))

private lemma trace_two (i : ℕ) : C 2 i = 2 := by
  induction i using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n a b => rw [step,a,b]; norm_num

private lemma diffR (z : ℝ) (i : ℕ) :
    C z (i+1) - C z i = (z-2)*R z i := by
  induction i with
  | zero => simp [R]
  | succ i ih =>
    rw [R,step]
    linarith only [ih]

private lemma least_le_R (z : ℝ) (n : ℕ) (k : ℕ) (hk : k ≤ n) :
    leastR z n ≤ R z k := by
  induction n with
  | zero => have : k = 0 := by omega
            rw [this,leastR]
  | succ n h =>
    rw [leastR]
    rcases eq_or_lt_of_le hk with e|e
    · rw [e]; exact min_le_right _ _
    exact (min_le_left _ _).trans (h (by omega))

private lemma least_pos (z : ℝ) (n : ℕ) (hs : ∀ i, i ≤ n → 0 < R z i) :
    0 < leastR z n := by
  induction n with
  | zero => exact hs 0 le_rfl
  | succ n ih =>
    rw [leastR]
    exact lt_min (ih fun j hj => hs j (by omega)) (hs (n+1) le_rfl)

theorem decreasing_root (h : ℕ) (hh : 1 ≤ h) :
    ∃ z : ℝ, z < 2 ∧ C z (h+1) = C z h ∧ ∀ i, i < h → C z (i+1) < C z i := by
  have left : leastR (-2) h < 0 := by
    apply lt_of_le_of_lt (least_le_R _ _ 1 hh)
    norm_num [R]
  have right : 0 < leastR 2 h := by
    apply least_pos
    intro i hbound
    clear hbound
    induction i with
    | zero => simp [R]
    | succ i ih => rw [R,trace_two]; exact add_pos ih zero_lt_two
  obtain ⟨z,_,zu,r⟩ := intermediate (by norm_num : (-2 : ℝ) ≤ 2) (boundLeast h) left right
  have lt : z < 2 := lt_of_le_of_ne zu (by intro eq; rw [eq] at r; exact right.ne' r)
  have nonneg (j : ℕ) (hj : j ≤ h) : 0 ≤ R z j := r ▸ least_le_R z h j hj
  have pos (j : ℕ) (hj : j < h) : 0 < R z j := by
    induction j with
    | zero => simp [R]
    | succ j ih =>
      have before := ih (by omega)
      have after := nonneg (j+2) (by omega)
      have e := diffR z (j+1)
      rw [R] at after
      apply lt_of_le_of_ne (nonneg _ (by omega))
      intro zero
      rw [← zero,mul_zero] at e
      rw [← zero] at after
      rw [R] at zero
      linarith
  have last : R z h = 0 := by
    refine Classical.byContradiction (fun no => ?_)
    have b : 0 < leastR z h := least_pos z h (by
      intro i hi
      rcases eq_or_lt_of_le hi with e|e
      · subst i; exact lt_of_le_of_ne (nonneg h le_rfl) (Ne.symm no)
      exact pos i e)
    exact b.ne' r
  refine ⟨z,lt,sub_eq_zero.mp ?_,?_⟩
  · rw [diffR,last,mul_zero]
  intro i hi
  exact sub_neg.mp ((diffR z i).trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr lt) (pos i hi)))

end AJT.Weights
