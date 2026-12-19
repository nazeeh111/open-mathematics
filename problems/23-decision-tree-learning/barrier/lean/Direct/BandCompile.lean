import Direct.BandTree

/-! An exact tree from a realizing tree by repeated simulation on high coefficients. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Band
set_option maxHeartbeats 1900000

variable {I K : Type} [Field K] [DecidableEq I] {H d k t : ℕ}

/-- Check the split rule on the true restriction at every prefix. -/
def follows (H : ℕ) (f : Map I K) : UniformBarrier.Tree I → Prop
  | .leaf _ => True
  | .ask i l r => Legal H f i ∧ follows H (pin f i false) l ∧ follows H (pin f i true) r

def Output (H d : ℕ) (f : Map I K) :=
  ∃ U : UniformBarrier.Tree I, observe K U = f ∧ follows H f U ∧ height U ≤ d

theorem steps_up {f : Map I K} (o : Output H d f) (le : d ≤ k) : Output H k f := by
  obtain ⟨U,e,g,h⟩ := o
  exact ⟨U,e,g,h.trans le⟩

theorem ask_output {f : Map I K} {i : I} (h : Legal H f i)
    (l : Output H d (pin f i false)) (r : Output H d (pin f i true)) :
    Output H (d+1) f := by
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
theorem phase {P : ℕ → Map I K → Prop}
    (relax : ∀ {d k f}, P d f → d ≤ k → P k f)
    (branch : ∀ {d f i}, Legal H f i →
      P d (pin f i false) → P d (pin f i true) → P (d+1) f)
    (d k t : ℕ) (hk : 0 < k)
    (proceed : ∀ T : UniformBarrier.Tree I, height T ≤ d → Below k (observe K T) →
      P t (observe K T)) (v : ℕ) (T A : UniformBarrier.Tree I)
    (ht : height T ≤ d) (ha : height A ≤ v)
    (low : Below (H*k) (observe K T))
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
        exact branch (allow low h) (right false) (right true)
      have sh := same.omit_test h
      rw [on_branch] at sh
      exact relax (ih T (trim i false l) ht al low sh) (by omega)

/-- Starting the next phase uses a restriction of the realizing tree. -/
theorem iterate (t H d : ℕ) (h : 0 < H) (T : UniformBarrier.Tree I) (ht : height T ≤ d)
    (b : Below (H^t) (observe K T)) :
    Output H (t*d) (observe K T) := by
  induction t generalizing T with
  | zero =>
    rw [pow_zero] at b
    refine ⟨.leaf (T.run (point ∅)),?_,trivial,by simp [height]⟩
    funext x
    exact (flat b x).symm
  | succ t ih =>
    rw [pow_succ'] at b
    rw [Nat.succ_mul]
    exact phase (H := H) (P := Output H) steps_up ask_output d (H^t) (t*d)
      (pow_pos h _) ih d T T ht ht b (fun _ _ => rfl)

theorem simulation [Fintype I] (K : Type) [Field K] (T : UniformBarrier.Tree I) (H t : ℕ)
    (h : 0 < H) (hd : height T < H^t) :
    ∃ U : UniformBarrier.Tree I, (∀ x, U.run x = T.run x) ∧ follows H (observe K T) U ∧
      height U ≤ t*height T ∧ U.leaves ≤ 2^(t*height T) := by
  obtain ⟨U,e,g,l⟩ := iterate t H (height T) h T le_rfl ((depth_degree K T).weaken hd)
  exact ⟨U,eq_labels e,g,l,(count U).trans (Nat.pow_le_pow_right (by decide) l)⟩

end Direct.Band
