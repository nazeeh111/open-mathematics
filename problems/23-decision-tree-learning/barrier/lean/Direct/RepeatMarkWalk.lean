import Direct.RepeatMark

/-!
# Finding the checked edge by a local walk

Starting at the lower extreme of a face, flip the free coordinates in
any order. Stop at the first label change. Only there do we check the
two endpoints after flipping each fixed bit. A successful precheck needs
no coverage on later steps of the walk.
-/

open UniformBarrier Direct.Repetition.Seed
namespace Direct.Repetition.Mark

variable {I : Type} [DecidableEq I] {t u : DT I} {x y z : Input I}
  {p : List (Frame I)} {K : Input I → Prop} {f : Input I → Bool}
  {F : Face I} {q : List I}

/-- Fill the listed coordinates, leaving all other answers unchanged. -/
def fill (q : List I) (z : Input I) (b : Bool) : Input I :=
  fun j => if j ∈ q then b else z j

/-- Each step asks for the new word. Equal labels allow the next step. -/
def Walked (K : Input I → Prop) (f : Input I → Bool) (F : Face I) :
    List I → Input I → Prop
  | [], _ => True
  | i :: q, x =>
    K (flip i x) ∧
      if f x = f (flip i x) then Walked K f F q (flip i x)
      else Checked K F x (flip i x)

/-- Both extremes were covered. A walk is needed only if they disagree. -/
def Prechecked (K : Input I → Prop) (f : Input I → Bool) (F : Face I)
    (q : List I) (z : Input I) : Prop :=
  let lo := fill q z false
  let hi := fill q z true
  K lo ∧ K hi ∧ (f lo ≠ f hi → Walked K f F q lo)

/-- The local walk finds a seen edge together with the pin checks. -/
theorem Walked.detect (walk : Walked K f F q x) (nd : q.Nodup)
    (free : ∀ i ∈ q, Free i F) (hx : Fits F x) (cx : K x)
    (low : ∀ i ∈ q, x i = false) (diff : f x ≠ f (fill q x true)) :
    ∃ k a b, Seen K f k F a b ∧ Checked K F a b := by
  induction q generalizing x with
  | nil =>
    have eq : fill [] x true = x := by funext j; simp [fill]
    exact (diff (congrArg f eq.symm)).elim
  | cons i q ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp nd
    have xi := low i (by simp)
    have fit : Fits F (flip i x) := by
      rintro ⟨j,b⟩ hj
      have ne : j ≠ i := by rintro rfl; exact free _ (by simp) b hj
      simpa [flip,ne] using hx (j,b) hj
    rw [Walked] at walk
    obtain ⟨ci,step⟩ := walk
    split at step
    · rename_i same
      apply ih step tail (fun j hj => free j (List.mem_cons_of_mem _ hj)) fit ci
      · intro j hj
        have ne : j ≠ i := by rintro rfl; contradiction
        simp [flip,ne,low j (List.mem_cons_of_mem _ hj)]
      · have eq : fill q (flip i x) true = fill (i :: q) x true := by
          funext j
          by_cases ne : j = i <;> simp [fill,flip,ne,xi]
        rwa [← same,eq]
    · rename_i change
      exact ⟨i,x,flip i x,⟨⟨xi,by simp [flip,xi],fun j ne => by simp [flip,ne],change⟩,
        ⟨cx,ci⟩,hx,fit⟩,step⟩

/-- Equal extrema force constancy for an increasing target. -/
theorem between_extremes (inc : Monotone f) (coords : ∀ i, i ∈ q ↔ Free i F)
    (hz : Fits F z) (hx : Fits F x) :
    f (fill q z false) ≤ f x ∧ f x ≤ f (fill q z true) := by
  have pinned (i : I) (out : i ∉ q) : x i = z i := by
    by_contra ne
    apply out
    exact (coords i).mpr fun b hb => ne ((hx (i,b) hb).trans (hz (i,b) hb).symm)
  constructor
  · apply inc
    intro i
    by_cases hi : i ∈ q
    · simp [fill,hi]
    · simp [fill,hi,pinned i hi]
  · apply inc
    intro i
    by_cases hi : i ∈ q
    · simp [fill,hi]
    · simp [fill,hi,pinned i hi]

/-- Any nonconstant prechecked face supplies the exact hypotheses used
to charge the marks. The order of the free coordinates is unrestricted. -/
theorem Prechecked.detect (check : Prechecked K f F q z) (inc : Monotone f)
    (nd : q.Nodup) (coords : ∀ i, i ∈ q ↔ Free i F) (hz : Fits F z)
    (hx : Fits F x) (hy : Fits F y) (change : f x ≠ f y) :
    ∃ k a b, Seen K f k F a b ∧ Checked K F a b := by
  have diff : f (fill q z false) ≠ f (fill q z true) := by
    intro eq
    obtain ⟨lx,ux⟩ := between_extremes inc coords hz hx
    obtain ⟨ly,uy⟩ := between_extremes inc coords hz hy
    rw [eq] at lx ly
    exact change (le_antisymm (ux.trans ly) (uy.trans lx))
  have free (i : I) (hi : i ∈ q) := (coords i).mp hi
  apply (check.2.2 diff).detect nd free _ check.1
  · intro i hi
    simp [fill,hi]
  · have eq : fill q (fill q z false) true = fill q z true := by
      funext j
      by_cases h : j ∈ q <;> simp [fill,h]
    rwa [eq]
  · rintro ⟨i,b⟩ hi
    have out : i ∉ q := fun h => free i h b hi
    simpa [fill,out] using hz (i,b) hi

/-- The history bound applies at every nonconstant prechecked entry.
The two words exhibiting nonconstancy need not be in the cache. -/
theorem spent_bound (path : Route t p u) (fr : Fresh t) (hist : Retained K t.run F p)
    (inc : Monotone t.run) (check : Prechecked K t.run F q z)
    (nd : q.Nodup) (coords : ∀ i, i ∈ q ↔ Free i F) (hz : Fits F z)
    (hx : Fits F x) (hy : Fits F y) (change : t.run x ≠ t.run y) :
    spent p ≤ height t := by
  obtain ⟨k,a,b,edge,localChecks⟩ := check.detect inc nd coords hz hx hy change
  exact (retained_edge path fr hist edge localChecks).2.2

end Direct.Repetition.Mark
