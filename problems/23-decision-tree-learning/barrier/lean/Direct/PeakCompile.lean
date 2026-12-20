import Direct.BandCompile

/-! Exact simulation for any monotone upper bound on the target degree as a function of the chosen term size. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Peak
open Direct.Band
set_option maxHeartbeats 1600000

variable {I K : Type} [Field K] {u : ℕ → ℕ} {d k t : ℕ}

/-- The cutoff is recomputed on the true restricted table. -/
def permits (u : ℕ → ℕ) (f : Map I K) (i : I) : Prop :=
  ∃ S : Finset I, i ∈ S ∧ cf f S ≠ 0 ∧ ∀ T, cf f T ≠ 0 → T.card ≤ u S.card

theorem can {f : Map I K} {i : I} (hu : Monotone u)
    (low : Below (u k + 1) f) (live : Active k f i) : permits u f i := by
  obtain ⟨S,hk,hi,ne⟩ := live
  exact ⟨S,hi,ne,fun T hT => le_trans (Nat.le_of_not_gt fun a => hT (low T a)) (hu hk)⟩

def rangeEnd (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => u (rangeEnd u t) + 1

theorem positive (u : ℕ → ℕ) (t : ℕ) : 0 < rangeEnd u t := by
  cases t <;> simp [rangeEnd]

variable [DecidableEq I]

/-- Check the split rule on the true restriction at every prefix. -/
def follows (u : ℕ → ℕ) (f : Map I K) : UniformBarrier.Tree I → Prop
  | .leaf _ => True
  | .ask i l r => permits u f i ∧ follows u (pin f i false) l ∧ follows u (pin f i true) r

def Output (u : ℕ → ℕ) (d : ℕ) (f : Map I K) :=
  ∃ U : UniformBarrier.Tree I, observe K U = f ∧ follows u f U ∧ height U ≤ d

theorem steps_up {f : Map I K} (o : Output u d f) (le : d ≤ k) : Output u k f := by
  obtain ⟨U,e,g,h⟩ := o
  exact ⟨U,e,g,h.trans le⟩

theorem ask_output {f : Map I K} {i : I} (h : permits u f i)
    (l : Output u d (pin f i false)) (r : Output u d (pin f i true)) :
    Output u (d+1) f := by
  obtain ⟨L,le,lf,lh⟩ := l
  obtain ⟨R,re,rf,rh⟩ := r
  refine ⟨.ask i L R,?_,⟨h,lf,rf⟩,?_⟩
  · funext x
    have e : observe K (.ask i L R) x =
        if i ∈ x then observe K R x else observe K L x := by
      by_cases a : i ∈ x <;> simp [observe,UniformBarrier.Tree.run,point,a]
    rw [e,le,re]
    by_cases a : i ∈ x
    · simp [a,pin,setBit,insert_eq_of_mem]
    simp [a,pin,setBit,erase_eq_of_not_mem]
  rw [height]
  omega

/-- The actual target has depth at most d. The auxiliary tree of height
at most v is only required to agree in degrees k and above. -/
theorem phase (hu : Monotone u) {P : ℕ → Map I K → Prop}
    (relax : ∀ {d k f}, P d f → d ≤ k → P k f)
    (branch : ∀ {d f i}, permits u f i →
      P d (pin f i false) → P d (pin f i true) → P (d+1) f)
    (d k t : ℕ) (hk : 0 < k)
    (proceed : ∀ T : UniformBarrier.Tree I, height T ≤ d → Below k (observe K T) →
      P t (observe K T)) (v : ℕ) (T A : UniformBarrier.Tree I)
    (ht : height T ≤ d) (ha : height A ≤ v)
    (low : Below (u k + 1) (observe K T))
    (same : Same k (observe K T) (observe K A)) :
    P (t+v) (observe K T) := by
  induction v generalizing T A with
  | zero =>
    cases A with
    | leaf b =>
      apply proceed T ht
      intro S hs
      rw [same S hs]
      exact constant_below (if b then 1 else 0) hk S hs
    | ask i l r => simp [height] at ha
  | succ v ih =>
    cases A with
    | leaf b =>
      apply relax (d := t) _ (by omega)
      apply proceed T ht
      intro S hs
      rw [same S hs]
      exact constant_below (if b then 1 else 0) hk S hs
    | ask i l r =>
      rw [height] at ha
      have al : height (trim i false l) ≤ v := (height_trim _ _ _).trans (by omega)
      by_cases h : Active k (observe K T) i
      · have ar : height (trim i true r) ≤ v := (height_trim _ _ _).trans (by omega)
        have right (b : Bool) :
            P (t+v) (pin (observe K T) i b) := by
          have sh := same.pin_both i b
          rw [on_branch,← restrict_tree] at sh
          have bh := low.condition i b
          rw [← restrict_tree] at bh ⊢
          apply ih (trim i b T) _ ((height_trim _ _ _).trans ht) _ bh sh
          cases b
          · exact al
          exact ar
        exact branch (can hu low h) (right false) (right true)
      have sh := same.omit_test h
      rw [on_branch] at sh
      exact relax (ih T (trim i false l) ht al low sh) (by omega)


/-- One restart per iteration of the endpoint recurrence. -/
theorem iterate (t d : ℕ) (hu : Monotone u) (T : UniformBarrier.Tree I) (ht : height T ≤ d)
    (b : Below (rangeEnd u t) (observe K T)) :
    Output u (t*d) (observe K T) := by
  induction t generalizing T with
  | zero =>
    rw [rangeEnd] at b
    refine ⟨.leaf (T.run (point ∅)),?_,trivial,by simp [height]⟩
    funext x
    exact (flat b x).symm
  | succ t ih =>
    rw [rangeEnd] at b
    rw [Nat.succ_mul]
    exact phase (P := Output u) hu steps_up ask_output d (rangeEnd u t) (t*d)
      (positive u t) ih d T T ht ht b (fun _ _ => rfl)

theorem simulation [Fintype I] (K : Type) [Field K] (T : UniformBarrier.Tree I) (t : ℕ)
    (hu : Monotone u) (hd : height T < rangeEnd u t) :
    ∃ U : UniformBarrier.Tree I, (∀ x, U.run x = T.run x) ∧ follows u (observe K T) U ∧
      height U ≤ t*height T ∧ U.leaves ≤ 2^(t*height T) := by
  obtain ⟨U,e,g,l⟩ := iterate t (height T) hu T le_rfl ((depth_degree K T).weaken hd)
  exact ⟨U,eq_labels e,g,l,(count U).trans (Nat.pow_le_pow_right (by decide) l)⟩

end Direct.Peak
