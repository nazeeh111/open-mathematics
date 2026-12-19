import Direct.BandBase

/-! Exact high-degree phases followed by one weak predictor. The sign gap is summed over the uniform cube. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Band
set_option maxHeartbeats 1900000

variable {I : Type} [DecidableEq I] {S U X : Finset I} {i : I}
  {f : Map I ℚ} {r H d k : ℕ} {L R : UniformBarrier.Tree I}

theorem gap_children (a : i ∉ U) (b : i ∉ X) (f : Map I ℚ) :
    gap (insert i U) X f (.ask i L R) =
      gap U X (pin f i false) L + gap U (insert i X) (pin f i true) R := by
  rw [gap_insert a]
  unfold gap
  congr 1
  · apply sum_congr rfl
    intro Y hY
    have c : i ∉ Y := fun x => a (mem_powerset.mp hY x)
    have h : i ∉ Y ∪ X := by simp [c,b]
    simp [signVal,observe,UniformBarrier.Tree.run,point,c,b,pin,setBit,erase_eq_of_not_mem h]
  apply sum_congr rfl
  intro Y _
  simp [signVal,observe,UniformBarrier.Tree.run,point,pin,setBit]

theorem Accurate.combine (l : Accurate r (pin f i false) L) (u : Accurate r (pin f i true) R)
    (act : Legal H f i) : Accurate r f (.ask i L R) := by
  intro U X c h
  obtain ⟨S,hi,nz,_⟩ := act
  have a := c S nz hi
  have b := disjoint_left.mp h a
  have j := not_mem_erase i U
  have k : Disjoint (insert i (U.erase i)) X := by rwa [insert_erase a]
  have t := l _ _ (c.after i false) (away k)
  have z := u _ _ (c.after i true) (more k j)
  rw [← insert_erase a,gap_children j b,card_insert_of_not_mem j,pow_succ]
  linarith only [t,z]

/-- All splits are legal up to the final r levels of testing.
The bound is an upper bound on the number of exceptions along each path. -/
def tailOK (H r : ℕ) (f : Map I ℚ) : UniformBarrier.Tree I → Prop
  | .leaf _ => True
  | .ask i l u => height (.ask i l u) ≤ r ∨
      Legal H f i ∧ tailOK H r (pin f i false) l ∧ tailOK H r (pin f i true) u

def Approx (H r d : ℕ) (f : Map I ℚ) :=
  ∃ L : UniformBarrier.Tree I, Accurate r f L ∧ tailOK H r f L ∧ height L ≤ d

theorem more_depth (o : Approx H r d f) (le : d ≤ k) : Approx H r k f := by
  obtain ⟨T,e,g,h⟩ := o
  exact ⟨T,e,g,h.trans le⟩

theorem combine (h : Legal H f i)
    (l : Approx H r d (pin f i false)) (u : Approx H r d (pin f i true)) :
    Approx H r (d+1) f := by
  obtain ⟨P,x,y,z⟩ := l
  obtain ⟨Q,a,b,c⟩ := u
  exact ⟨.ask i P Q,x.combine a h,Or.inr ⟨h,y,b⟩,by rw [height];omega⟩

theorem iter_weak (t H r d : ℕ) (h : 0 < H) (hr : 0 < r)
    (T : UniformBarrier.Tree I) (ht : height T ≤ d)
    (b : Below (H^t*(r+1)) (observe ℚ T)) :
    Approx H r (r+t*d) (observe ℚ T) := by
  induction t generalizing T with
  | zero =>
    rw [pow_zero,one_mul] at b
    obtain ⟨U,depth,good⟩ := base hr b
    refine ⟨U,good,?_,by simpa using depth⟩
    cases U
    · trivial
    exact Or.inl depth
  | succ t ih =>
    rw [pow_succ',mul_assoc] at b
    rw [Nat.succ_mul,← add_assoc]
    exact phase (H := H) (P := Approx H r) more_depth combine d (H^t*(r+1)) (r+t*d)
      (by positivity) ih d T T ht ht b (fun _ _ => rfl)

theorem prediction [Fintype I] (T : UniformBarrier.Tree I) (H t r : ℕ)
    (h : 0 < H) (hr : 0 < r) (hd : height T < H^t*(r+1)) :
    ∃ L : UniformBarrier.Tree I, tailOK H r (observe ℚ T) L ∧
      height L ≤ r+t*height T ∧ L.leaves ≤ 2^(r+t*height T) ∧
      2*(2:ℚ)^(Fintype.card I) ≤ 2^r * gap univ ∅ (observe ℚ T) L := by
  obtain ⟨L,a,g,l⟩ := iter_weak t H r (height T) h hr T le_rfl
    ((depth_degree ℚ T).weaken hd)
  exact ⟨L,g,l,(count L).trans (Nat.pow_le_pow_right (by decide) l),
    by simpa using a univ ∅ (fun _ _ => subset_univ _) (by simp)⟩

end Direct.Band
