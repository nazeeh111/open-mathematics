import Std

namespace StripPruning

/-- A certificate supplies supersets of the two label images, and forward
and backward closed supersets of the two reachable overlap vertex sets. -/
structure Round where
  leftLabels : Nat
  rightLabels : Nat
  forward : Nat
  backward : Nat
  after : Nat

def tail (w : Nat) := w%729
def head (w : Nat) := w/9

def passes (step : Round) (e f w : Nat) : Bool :=
  step.forward.testBit (tail w) && step.backward.testBit (head w) &&
  step.leftLabels.testBit f && step.rightLabels.testBit e

def rowOK (step : Round) (e f w : Nat) : Bool :=
  step.leftLabels.testBit e && step.rightLabels.testBit f &&
  (!step.forward.testBit (tail w) || step.forward.testBit (head w)) &&
  (!step.backward.testBit (head w) || step.backward.testBit (tail w)) &&
  (!passes step e f w || step.after.testBit w)

def checked (e f : Nat → Nat) (before : Nat) (step : Round) : Bool :=
  step.forward.testBit 364 && step.backward.testBit 364 &&
  (List.range 6561).all (fun w => !before.testBit w || rowOK step (e w) (f w) w)

private theorem forward_all (q : Int → Prop) (lo r : Int) (hr : 0<r)
    (base : ∀ t, t<lo → q t) (step : ∀ t, q t → q (t+r)) (t : Int) : q t := by
  have reach (n : Nat) : ∀ z : Int, z<lo+n → q z := by
    induction n with
    | zero => intro z hz; exact base z (by omega)
    | succ n ih =>
      intro z hz
      have v:=step (z-r) (ih (z-r) (by omega))
      simpa using v
  exact reach (t-lo+1).toNat t (by omega)

private theorem backwards_all (q : Int → Prop) (hi r : Int) (hr : 0<r)
    (base : ∀ t, hi<t → q t) (step : ∀ t, q (t+r) → q t) (t : Int) : q t := by
  have h:=forward_all (fun z => q (-z)) (-hi) r hr (fun z hz => base _ (by omega))
    (fun z h => step (-(z+r)) (by rw [show -(z+r)+r= -z by omega]; exact h)) (-t)
  simpa using h

/-- A finite strip of local words with matching vertical labels and horizontal
overlap preserves every occurrence under any checked pruning round. -/
theorem preserves (e f : Nat → Nat) (before : Nat) (st : Round) (valid : checked e f before st=true)
    (window : Int → Nat) (r v lo hi : Int) (hr : 0<r) (bounded : ∀ t, window t<6561)
    (padding : ∀ t, t<lo ∨ hi<t → window t=3280)
    (overlap : ∀ t, head (window t)=tail (window (t+r)))
    (matchLabel : ∀ t, e (window t)=f (window (t+v)))
    (inhabited : ∀ t, before.testBit (window t)=true) : ∀ t, st.after.testBit (window t)=true := by
  have ch:=Bool.and_eq_true_iff.mp valid
  have seeds:=Bool.and_eq_true_iff.mp ch.1
  have rule (t : Int) := List.all_eq_true.mp ch.2 (window t) (List.mem_range.mpr (bounded t))
  have laws (t : Int) := by
    have h:=rule t
    simp only [inhabited,Bool.not_true,Bool.false_or] at h
    exact h
  have unpack (t : Int) := by
    have h:=laws t
    simp only [rowOK,Bool.and_eq_true_iff,Bool.or_eq_true,Bool.not_eq_true'] at h
    exact h
  have fr : ∀ t, st.forward.testBit (tail (window t))=true := by
    intro z
    refine forward_all (fun t => st.forward.testBit (tail (window t))=true) lo r hr ?_ ?_ z
    · intro t h; rw [padding t (Or.inl h)]; exact seeds.1
    · intro t h; rw [←overlap]
      exact ((unpack t).1.1.2).resolve_left (by simp [h])
  have bk : ∀ t, st.backward.testBit (head (window t))=true := by
    intro z
    refine backwards_all (fun t => st.backward.testBit (head (window t))=true) hi r hr ?_ ?_ z
    · intro t h; rw [padding t (Or.inr h)]; exact seeds.2
    · intro t next
      have v:=((unpack (t+r)).1.2).resolve_left (by simp [next])
      simpa only [overlap t] using v
  intro t
  have lf := (unpack (t-v)).1.1.1.1
  have rt := (unpack (t+v)).1.1.1.2
  rw [matchLabel] at lf
  simp only [Int.sub_add_cancel] at lf
  rw [←matchLabel] at rt
  have ok : passes st (e (window t)) (f (window t)) (window t)=true := by
    simp [passes,fr,bk,lf,rt]
  exact (unpack t).2.resolve_left (by simp [ok])

end StripPruning
