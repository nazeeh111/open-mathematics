import Direct.RepeatMarkPath
import Direct.RepeatSeedCommon

/-!
# The spent-ancestor bound for the exact learner

The cache is represented by the predicate K on words it covers. Labels
come from the target itself. Checking a seen edge additionally requires
coverage after each single flip of a pinned coordinate.
-/

open UniformBarrier Direct.Repetition.Seed
namespace Direct.Repetition.Mark

variable {I : Type} {t u : DT I} {k i : I} {x y : Input I}
  {p : List (Frame I)} {K : Input I → Prop} {f : Input I → Bool} {A F : Face I}

def spent : List (Frame I) → ℕ
  | [] => 0
  | a :: p => (if a.marked then 1 else 0) + spent p

/-- The current face retains the raw queries. For each mark it still
contains a witnessing face's pins, excluding that ancestor's own query. -/
def Retained (K : Input I → Prop) (f : Input I → Bool) (F : Face I)
    (p : List (Frame I)) : Prop :=
  ∀ a ∈ p, (a.bit,a.answer) ∈ F ∧ (a.marked = true →
    ∃ A ⊆ F, Free a.bit A ∧ ¬ ∃ x y, Seen K f a.bit A x y)

theorem Retained.follows (hist : Retained K f F p) (hx : Fits F x) : Follows x p := by
  induction p with
  | nil => trivial
  | cons a p ih =>
    exact ⟨hx _ (hist a (by simp)).1,ih (fun b hb => hist b (List.mem_cons_of_mem _ hb))⟩

variable [DecidableEq I]

/-- Look up the two endpoints after each pin is flipped, separately. -/
def Checked (K : Input I → Prop) (F : Face I) (x y : Input I) : Prop :=
  ∀ i b, (i,b) ∈ F → K (flip i x) ∧ K (flip i y)

/-- At a checked word the absence of a seen edge forces equality of
these two labels. No coverage elsewhere is required. -/
theorem unchanged (sub : A ⊆ F) (free : Free i A) (none : ¬ ∃ x y, Seen K f i A x y)
    (hx : Fits F x) (cx : K x) (ci : K (flip i x)) : f (flip i x) = f x := by
  have ha : Fits A x := fun p hp => hx p (sub hp)
  have hi : Fits A (flip i x) := by
    rintro ⟨j,b⟩ hj
    have ne : j ≠ i := by rintro rfl; exact free b hj
    simpa [flip,ne] using ha (j,b) hj
  have same (j : I) (ne : j ≠ i) : x j = flip i x j := by simp [flip,ne]
  by_contra diff
  apply none
  cases h : x i
  · exact ⟨x,flip i x,⟨h,by simp [flip,h],same,Ne.symm diff⟩,⟨cx,ci⟩,ha,hi⟩
  · exact ⟨flip i x,x,⟨by simp [flip,h],h,fun j ne => (same j ne).symm,diff⟩,⟨ci,cx⟩,hi,ha⟩

/-- A mark rules out an i-edge on its retained witness. Hence, after
flipping i, we still have a changing edge in the original direction k. -/
theorem Checked.changes (check : Checked K F x y) (hist : Retained K f F p)
    (edge : Seen K f k F x y) :
    ∀ a ∈ p, a.marked = true → Pivotal f k (flip a.bit x) (flip a.bit y) := by
  intro a ha mark
  obtain ⟨pin,record⟩ := hist a ha
  obtain ⟨A,sub,free,none⟩ := record mark
  obtain ⟨cx,cy⟩ := check _ _ pin
  have off : k ≠ a.bit := by
    intro eq
    exact edge.free a.answer (eq.symm ▸ pin)
  refine ⟨by simp [flip,off,edge.low],by simp [flip,off,edge.high],?_,?_⟩
  · intro j hj
    simp only [flip,edge.same j hj]
  · rw [unchanged sub free none edge.fits.1 edge.covered.1 cx,
        unchanged sub free none edge.fits.2 edge.covered.2 cy]
    exact edge.change

/-- All marked frames have an occurrence of the very same bit k in
the opposite subtree, reached by both flipped words. -/
theorem Route.siblings (path : Route t p u) (fr : Fresh t) (fx : Follows x p)
    (fy : Follows y p)
    (changes : ∀ a ∈ p, a.marked = true → Pivotal t.run k (flip a.bit x) (flip a.bit y)) :
    ∀ a ∈ p, a.marked = true →
      ∃ v : Occ k a.sibling, Fits v.path (flip a.bit x) ∧ Fits v.path (flip a.bit y) := by
  intro a ha mark
  have e := changes a ha mark
  have diff := e.change
  rw [path.run_flip fr fx ha,path.run_flip fr fy ha] at diff
  exact Pivotal.reaches (t := a.sibling) ⟨e.low,e.high,e.same,diff⟩

theorem spent_le_forks (siblings : ∀ a ∈ p, a.marked = true → 0 < count k a.sibling) :
    spent p ≤ forks k p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [spent,forks]
    apply Nat.add_le_add _ (ih fun b hb => siblings b (List.mem_cons_of_mem _ hb))
    by_cases h : a.marked = true
    · simp [h,siblings a (by simp) h]
    · simp [h]

/-- A single occurrence below the prefix accounts for every mark.
In the full tree its isolator has room for all those marks as well as
the forks below the prefix. For read-r trees compose the final bound
with `height_le_read` to obtain r − 1. -/
theorem retained_edge (path : Route t p u) (fr : Fresh t) (hist : Retained K t.run F p)
    (edge : Seen K t.run k F x y) (check : Checked K F x y) :
    (∀ a ∈ p, a.marked = true →
      ∃ v : Occ k a.sibling, Fits v.path (flip a.bit x) ∧ Fits v.path (flip a.bit y)) ∧
    (∃ w : Occ k u, Fits w.path x ∧ Fits w.path y ∧
      ∃ v : Occ k t, Fits v.path x ∧ Fits v.path y ∧
        spent p + w.isolator.card ≤ v.isolator.card) ∧
    spent p ≤ height t := by
  have fx := hist.follows edge.fits.1
  have fy := hist.follows edge.fits.2
  have sib := path.siblings fr fx fy (check.changes hist edge)
  have cost : spent p ≤ forks k p := by
    apply spent_le_forks
    intro a ha mark
    obtain ⟨v,_,_⟩ := sib a ha mark
    exact v.positive
  have diff := edge.change
  rw [path.run fx,path.run fy] at diff
  have sub : Pivotal u.run k x y := ⟨edge.low,edge.high,edge.same,diff⟩
  obtain ⟨w,wx,wy⟩ := sub.reaches
  obtain ⟨v,size,join⟩ := path.lift fr w
  have fits (z : Input I) : Fits v.path z ↔ Follows z p ∧ Fits w.path z := by
    rw [join,fits_join]
  have cap := height_spec t k v
  exact ⟨sib,⟨w,wx,wy,v,(fits x).mpr ⟨fx,wx⟩,(fits y).mpr ⟨fy,wy⟩,by omega⟩,by omega⟩

end Direct.Repetition.Mark
