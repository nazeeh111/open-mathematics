import Prophet58.Sharp
import Prophet58.Information

/-! Live visits for a calibrated policy. Coordinates at a test are
the number of future draws and the number of slots other than the
one used by a current acceptance. A surplus of slots is permitted. -/
namespace Prophet58.Crossing
noncomputable section
open Set Threshold MeasureTheory
set_option maxHeartbeats 1800000

abbrev Test := ℕ → ℕ → ℝ → ℝ
abbrev Sum := Test → ℝ

def flat (f : ℝ → ℝ) : Test := fun _ _ => f

def branch (n j : ℕ) (P : Label) (S R : Sum) : Sum :=
  fun f => P.avg (f n j) + mix P.rate (S f) (R f)

inductive Visits : ℕ → ℕ → Sum → Prop where
  | empty (j : ℕ) : Visits 0 j 0
  | spent (n : ℕ) : Visits n 0 0
  | visit {n j : ℕ} {S R : Sum} (P : Label) (s : Visits n j S)
      (r : Visits n (j+1) R) : Visits (n+1) (j+1) (branch n j P S R)

variable {S R : Sum} {n k j b m : ℕ} {p : ℝ} {A : Functional}

theorem surplus (P : Label) (hn : n ≤ j) :
    ∃ R, Visits n j R ∧ ∀ f, R (flat f) = n * P.avg f := by
  induction n generalizing j with
  | zero => exact ⟨0,Visits.empty j,by simp⟩
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨S,hS,l⟩ := ih (j := j) (by omega)
      obtain ⟨R,hR,r⟩ := ih (j := j+1) (by omega)
      refine ⟨_,Visits.visit P hS hR,?_⟩
      intro f
      rw [branch,l,r,Nat.cast_succ]
      unfold flat mix
      ring

theorem expand (h : Schedule p j b A) :
    ∃ R, Visits (j+b) j R ∧ ∀ f, R (flat f) = A f := by
  induction h with
  | exhausted b => exact ⟨_,Visits.spent _,fun _ => rfl⟩
  | forced j P _ =>
    obtain ⟨R,hR,r⟩ := surplus P (le_refl (j+1))
    rw [Nat.add_zero]
    exact ⟨R,hR,by intro f; rw [r,Nat.cast_succ]⟩
  | @visit j b S T P _ _ _ _ _ hs ht =>
    obtain ⟨s,vs,es⟩ := hs
    obtain ⟨r,vr,er⟩ := ht
    rw [show j+1+b=j+(b+1) by omega] at vr
    rw [show j+1+(b+1)=j+(b+1)+1 by omega]
    refine ⟨_,Visits.visit P vs vr,?_⟩
    intro f
    rw [branch,es,er]
    rfl

def Exact (k m : ℕ) (R : Sum) : Prop :=
  Visits (k+m+2) (k+1) R ∧ ∀ f, Continuous f →
    R (flat f) = val (k+1) (k+m+2) * supply k m f

theorem attain (k m : ℕ) : ∃ R, Exact k m R := by
  obtain ⟨_,_,A,hA,h⟩ := calibrated k m
  obtain ⟨R,v,e⟩ := expand hA
  rw [show k+1+(m+1)=k+m+2 by omega] at v
  exact ⟨R,v,fun f hf => (e f).trans (h f hf)⟩

def Regular (f : Test) : Prop := ∀ i j, Continuous (f i j)

theorem Visits.mono (h : Visits n k R) {f g : Test} (hf : Regular f) (hg : Regular g)
    (e : ∀ i < n, ∀ j < k, ∀ p ∈ unit, f i j p ≤ g i j p) : R f ≤ R g := by
  induction h with
  | empty | spent => exact le_rfl
  | @visit n j S T P _ _ hs ht =>
    unfold branch
    apply add_le_add
    · exact integral_mono_ae (P.finite (hf n j)) (P.finite (hg n j))
        (P.support.mono fun x hx => e n (by omega) j (by omega) x hx)
    · refine mix_mono (rate_range P).1 (rate_range P).2 (hs ?_) (ht ?_)
      · intro i hi l hl
        exact e i (by omega) l (by omega)
      · intro i hi l hl
        exact e i (by omega) l hl

theorem Visits.add (h : Visits n k R) {f g : Test} (hf : Regular f) (hg : Regular g) :
    R (fun i j p => f i j p + g i j p) = R f + R g := by
  induction h with
  | empty | spent => simp
  | @visit n j S T P _ _ hs ht =>
    unfold branch Label.avg
    rw [hs,ht,integral_add (P.finite (hf n j)) (P.finite (hg n j))]
    unfold mix
    ring

theorem Visits.scale (h : Visits n k R) (c : ℝ) (f : Test) :
    R (fun i j p => c * f i j p) = c * R f := by
  induction h with
  | empty | spent => simp
  | @visit n j S T P _ _ hs ht =>
    unfold branch Label.avg
    rw [hs,ht,integral_const_mul]
    unfold mix
    ring

theorem Visits.sub (h : Visits n k R) {f g : Test} (hf : Regular f) (hg : Regular g) :
    R (fun i j p => f i j p - g i j p) = R f - R g := by
  have c : Regular (fun i j p => (-1:ℝ)*g i j p) :=
    fun i j => continuous_const.mul (hg i j)
  simpa only [neg_one_mul, sub_eq_add_neg] using
    (h.add hf c).trans (congrArg (fun x => R f + x) (h.scale (-1) g))

theorem Visits.line (h : Visits n k R) (D : Table) (l : ∀ i, D i 0 = 0)
    (r : ∀ j, D 0 j = 0) : R (Threshold.line D) = D n k := by
  induction h with
  | empty j => exact (r j).symm
  | spent i => exact (l i).symm
  | @visit n j S T P _ _ hs ht =>
    have c : Continuous (fun p => mix p (D n j) (D n (j+1))) := by
      unfold mix
      fun_prop
    have e : P.avg (Threshold.line D n j) = D (n+1) (j+1) -
        mix P.rate (D n j) (D n (j+1)) := by
      rw [← avg_mix]
      unfold Label.avg
      simp only [Threshold.line]
      rw [integral_sub (integrable_const _) (P.finite c),integral_const,
        measureReal_univ_eq_one,one_smul]
    rw [branch,hs,ht,e]
    ring

end
end Prophet58.Crossing
