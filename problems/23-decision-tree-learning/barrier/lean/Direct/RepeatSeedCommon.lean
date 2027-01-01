import Direct.RepeatSeed

/-!
# Common pins of the seen pivotal edges

An edge consists of two actual words whose labels differ. The predicate K
specifies which words are covered by the current cache. K may omit words
from the cube. In particular no completeness of the edge list is assumed.

For an occurrence v of j in a fresh tree, the seen j-edges on the isolator
of v are exactly those on the full earlier path. This recovers every pin on
that path from the common answers of the seen edges.
-/

open Finset UniformBarrier

namespace Direct.Repetition.Seed

variable {I : Type} {i j : I} {a b : Bool} {x y : Input I}
  {K : Input I → Prop} {f : Input I → Bool} {A B Y : Face I} {t : DT I} {h : ℕ}

/-- Orient the edge by the value of j. Either direction of label change works. -/
structure Pivotal (f : Input I → Bool) (j : I) (x y : Input I) : Prop where
  low : x j = false
  high : y j = true
  same : ∀ i, i ≠ j → x i = y i
  change : f x ≠ f y

/-- Both endpoints are covered and satisfy the indicated face. -/
structure Seen (K : Input I → Prop) (f : Input I → Bool)
    (j : I) (A : Face I) (x y : Input I) : Prop extends Pivotal f j x y where
  covered : K x ∧ K y
  fits : Fits A x ∧ Fits A y

theorem Seen.shrink (e : Seen K f j A x y) (sub : B ⊆ A) : Seen K f j B x y :=
  ⟨e.toPivotal,e.covered,fun p hp => e.fits.1 p (sub hp),fun p hp => e.fits.2 p (sub hp)⟩

theorem Seen.free (e : Seen K f j A x y) : Free j A := by
  intro b mem
  have eq : x j = y j := (e.fits.1 (j,b) mem).trans (e.fits.2 (j,b) mem).symm
  exact Bool.false_ne_true (e.low.symm.trans (eq.trans e.high))

variable [DecidableEq I]

/-- Both endpoints follow the same path to a question about j. -/
theorem Pivotal.reaches (e : Pivotal t.run j x y) :
    ∃ v : Occ j t, Fits v.path x ∧ Fits v.path y := by
  induction t with
  | leaf => exact (e.change rfl).elim
  | ask i l r ihl ihr =>
    by_cases eq : i = j
    · subst i
      exact ⟨.root l r, by simp [Fits,Occ.path]⟩
    cases val : x i with
    | false =>
      have val' := (e.same i eq).symm.trans val
      have diff : l.run x ≠ l.run y := by
        simpa [UniformBarrier.Tree.run,val,val'] using e.change
      obtain ⟨v,vx,vy⟩ := ihl ⟨e.low,e.high,e.same,diff⟩
      exact ⟨.left i r v,fits_insert.mpr ⟨val,vx⟩,fits_insert.mpr ⟨val',vy⟩⟩
    | true =>
      have val' := (e.same i eq).symm.trans val
      have diff : r.run x ≠ r.run y := by
        simpa [UniformBarrier.Tree.run,val,val'] using e.change
      obtain ⟨v,vx,vy⟩ := ihr ⟨e.low,e.high,e.same,diff⟩
      exact ⟨.right i l v,fits_insert.mpr ⟨val,vx⟩,fits_insert.mpr ⟨val',vy⟩⟩

/-- Even one endpoint fitting the isolator suffices. -/
theorem Occ.earlier_pins (v : Occ j t) (fr : Fresh t)
    (e : Pivotal t.run j x y) (pins : Fits v.isolator x) :
    Fits v.path x ∧ Fits v.path y := by
  obtain ⟨w,wx,wy⟩ := e.reaches
  rw [v.isolates w fr pins wx]
  exact ⟨wx,wy⟩

theorem Occ.seen_iff (v : Occ j t) (fr : Fresh t) :
    Seen K t.run j v.isolator x y ↔ Seen K t.run j v.path x y := by
  constructor
  · intro e
    exact ⟨e.toPivotal,e.covered,v.earlier_pins fr e.toPivotal e.fits.1⟩
  · exact fun e => e.shrink v.subset

variable [Fintype I]

/-- Use this face as a seed only if a seen edge exists. -/
noncomputable def common (K : Input I → Prop) (f : Input I → Bool)
    (j : I) (B : Face I) : Face I := by
  classical
  exact univ.filter fun p => ∀ x y, Seen K f j B x y → x p.1 = p.2 ∧ y p.1 = p.2

theorem mem_common {p : I × Bool} :
    p ∈ common K f j B ↔ ∀ x y, Seen K f j B x y → x p.1 = p.2 ∧ y p.1 = p.2 := by
  classical
  simp only [common,mem_filter,mem_univ,true_and]

theorem Seen.on_common (e : Seen K f j B x y) : Seen K f j (common K f j B) x y :=
  ⟨e.toPivotal,e.covered,fun _ hp => (mem_common.mp hp x y e).1,
    fun _ hp => (mem_common.mp hp x y e).2⟩

/-- Every earlier answer is among the pins shared by the seen edges. -/
theorem Occ.path_subset_common (v : Occ j t) (fr : Fresh t) :
    v.path ⊆ common K t.run j v.isolator := by
  intro p hp
  refine mem_common.mpr fun x y e => ?_
  have ok := ((v.seen_iff fr).mp e).fits
  exact ⟨ok.1 p hp,ok.2 p hp⟩

/-- When a seen edge witnesses the raw path and the remembered answers Y,
the same edge witnesses both the short isolator and the recovered face
together with Y. In particular their union leaves j free. -/
theorem Occ.success (v : Occ j t) (fr : Fresh t)
    (limit : ∀ w : Occ j t, w.isolator.card ≤ h)
    (e : Seen K t.run j (v.path ∪ Y) x y) :
    let B := v.isolator
    let M := common K t.run j B
    B ⊆ v.path ∧ B.card ≤ h ∧ Free j B ∧ Seen K t.run j B x y ∧
    v.path ⊆ M ∧ Free j (M ∪ Y) ∧ Seen K t.run j (M ∪ Y) x y := by
  have onB := (v.seen_iff fr).mpr (e.shrink subset_union_left)
  have onM := onB.on_common
  have keep : Seen K t.run j (common K t.run j v.isolator ∪ Y) x y := by
    refine ⟨e.toPivotal,e.covered,?_,?_⟩
    · intro p hp
      exact (mem_union.mp hp).elim (onM.fits.1 p) fun hy =>
        e.fits.1 p (mem_union_right _ hy)
    · intro p hp
      exact (mem_union.mp hp).elim (onM.fits.2 p) fun hy =>
        e.fits.2 p (mem_union_right _ hy)
  exact ⟨v.subset,limit v,onB.free,onB,v.path_subset_common fr,keep.free,keep⟩

/-- Remembering a single disagreement with a recovered pin excludes every
seen j-edge on the earlier path, even after forgetting the other successes. -/
theorem Occ.failure (v : Occ j t)
    (pin : (i,b) ∈ common K t.run j v.isolator) (disagree : a ≠ b) :
    ¬ ∃ x y, Seen K t.run j (v.path ∪ insert (i,a) Y) x y := by
  rintro ⟨x,y,e⟩
  have onB := e.shrink (v.subset.trans subset_union_left)
  have actual : x i = a := e.fits.1 (i,a) (mem_union_right _ (mem_insert_self _ _))
  have forced : x i = b := (mem_common.mp pin x y onB).1
  exact disagree (actual.symm.trans forced)

end Direct.Repetition.Seed
