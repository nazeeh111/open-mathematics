import Direct.SweepCount

/-! Fixing any number of true controls preserves the interval promise. -/

open Finset Direct.Address
open scoped Classical
noncomputable section
namespace Direct.Sweep

variable {I : Type} {f : Finset I → Prop} {P Q U V R S C A B : Finset I}

/-- High pins H, low pins A minus H. -/
def patch (f : Finset I → Prop) (A H X : Finset I) := f (H ∪ (X \ A))

variable {H : Finset I} {w : ℕ}

theorem patch_mono (m : Monotone f) (A H : Finset I) : Monotone (patch f A H) :=
  fun _ _ s => m (union_subset_union Subset.rfl (sdiff_subset_sdiff s Subset.rfl))

theorem away (s : Disjoint R (C \ A)) : Disjoint (R \ A) C :=
  disjoint_left.mpr fun _ m c => disjoint_left.mp s (mem_sdiff.mp m).1
    (mem_sdiff.mpr ⟨c, (mem_sdiff.mp m).2⟩)

theorem patched (s : R ⊆ C \ A) (X : Finset I) :
    patch f A H (R ∪ X) ↔ f ((H ∪ R) ∪ (X \ A)) := by
  have e : R \ A = R := Subset.antisymm sdiff_subset
    (fun _ i => mem_sdiff.mpr ⟨i,(mem_sdiff.mp (s i)).2⟩)
  rw [patch, union_sdiff_distrib, e, union_assoc]

theorem lift_live (s : R ⊆ C \ A) (a : Live (patch f A H) (C \ A) R) :
    Live f C (H ∪ R) := by
  obtain ⟨⟨X,b,t⟩,⟨Y,c,u⟩⟩ := a
  exact ⟨⟨X \ A,away b, (patched s _).mp t⟩,
    ⟨Y \ A,away c, fun y => u ((patched s _).mpr y)⟩⟩

theorem lift_edge {i : I} (s : R ⊆ C \ A) (free : i ∉ A)
    (a : Essential (patch f A H) (C \ A) R i) : Essential f C (H ∪ R) i := by
  obtain ⟨d,X,b,t,l,h⟩ := a
  have e : insert i X \ A = insert i (X \ A) := by
    ext j
    by_cases z : j = i
    · simp [z,free]
    · simp [z]
  rw [patched s, e] at h
  exact ⟨fun z => d (mem_sdiff.mpr ⟨z,free⟩), X \ A,away b,fun z => t (mem_sdiff.mp z).1,
    fun z => l ((patched s _).mpr z),h⟩

theorem subset_end {X Y : Finset I} (p : Path f C U V X Y) : Y ⊆ V := by
  cases p with
  | start _ up _ => exact up
  | step _ _ up _ => exact up

theorem lift_path {X Y : Finset I} (v : V ⊆ C \ A)
    (p : Path (patch f A H) (C \ A) U V X Y) :
    Path f C (H ∪ U) (H ∪ V) (H ∪ X) (H ∪ Y) := by
  induction p with
  | start lo up live =>
    exact .start (union_subset_union Subset.rfl lo) (union_subset_union Subset.rfl up)
      (lift_live (up.trans v) live)
  | @step Y Z prev lo up good ih =>
    have y := (subset_end prev).trans v
    have z := up.trans v
    refine .step ih (union_subset_union Subset.rfl lo) (union_subset_union Subset.rfl up)
      ⟨lift_live y good.1, lift_live z good.2.1, ?_⟩
    have e : (H ∪ Y) ∪ (H ∪ Z) = H ∪ (Y ∪ Z) := by
      ext
      simp only [mem_union]
      tauto
    rw [e]
    exact lift_live (union_subset y z) good.2.2

theorem lift_related (x : R ⊆ C \ A) (y : S ⊆ C \ A)
    (p : Related (patch f A H) (C \ A) R S) : Related f C (H ∪ R) (H ∪ S) := by
  have e : (H ∪ R) ∩ (H ∪ S) = H ∪ (R ∩ S) := by
    ext
    simp only [mem_inter,mem_union]
    tauto
  have i : (H ∪ R) ∪ (H ∪ S) = H ∪ (R ∪ S) := by
    ext
    simp only [mem_union]
    tauto
  rw [Related,e,i]
  exact lift_path (union_subset x y) p

theorem narrow_patch (h : Narrow f C w) (a : A ⊆ C) (b : H ⊆ A) :
    Narrow (patch f A H) (C \ A) w := by
  intro R sub live
  obtain ⟨X,sz,t⟩ := h (H ∪ R) (union_subset (b.trans a) (sub.trans sdiff_subset))
    (lift_live sub live)
  refine ⟨X,sz,?_⟩
  intro S u path i data
  have free : i ∉ A := by
    obtain ⟨_,Y,_,_,l,r⟩ := data
    intro m
    have e : (S ∪ insert i Y) \ A = (S ∪ Y) \ A := by
      ext j
      by_cases z : j = i
      · simp [z,m]
      · simp [z]
    rw [patch,e] at r
    exact l r
  exact t _ (union_subset (b.trans a) (u.trans sdiff_subset)) (lift_related sub u path)
    _ (lift_edge u free data)

end Direct.Sweep
