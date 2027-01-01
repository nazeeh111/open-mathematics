import Direct.RepeatMarkWalk

/-!
# Retaining the witnesses when earlier answers are forgotten

Store the witnesses on the raw path together with the remembered
disagreements Y. Their validity on this smaller set of pins is exactly
what permits a successful comparison to forget the rest of the table face.
-/

open UniformBarrier Direct.Repetition.Seed
namespace Direct.Repetition.Mark

variable {I : Type} {t u l r : DT I} {i : I} {p : List (Frame I)}
  {F G Y Z : Face I} {K : Input I → Prop} {f : Input I → Bool} {x y z : Input I}

theorem Retained.mono (hist : Retained K f F p) (sub : F ⊆ G) : Retained K f G p := by
  intro a ha
  obtain ⟨pin,record⟩ := hist a ha
  refine ⟨sub pin,fun mark => ?_⟩
  obtain ⟨A,inside,free,absent⟩ := record mark
  exact ⟨A,inside.trans sub,free,absent⟩

theorem Route.append {q : List (Frame I)} {v : DT I}
    (front : Route t p u) (back : Route u q v) : Route t (p ++ q) v := by
  induction front with
  | here => exact back
  | step b m _ ih => exact .step b m (ih back)

/-- Append one raw answer, with a possible mark. -/
def extend (p : List (Frame I)) (i : I) (l r : DT I) (b m : Bool) :=
  p ++ [Frame.mk i b (child l r (!b)) m]

theorem spent_extend (p : List (Frame I)) (i : I) (l r : DT I) (b m : Bool) :
    spent (extend p i l r b m) = spent p + if m then 1 else 0 := by
  induction p with
  | nil => simp [extend,spent]
  | cons a p ih =>
    change (if a.marked then 1 else 0) + spent (extend p i l r b m) =
      spent (a :: p) + if m then 1 else 0
    rw [spent,ih,Nat.add_assoc]

variable [DecidableEq I]

theorem raw_extend (p : List (Frame I)) (i : I) (l r : DT I) (b m : Bool) :
    raw (extend p i l r b m) = insert (i,b) (raw p) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change insert (a.bit,a.answer) (raw (extend p i l r b m)) =
      insert (i,b) (insert (a.bit,a.answer) (raw p))
    rw [ih,Finset.insert_comm]

variable [Fintype I]

/-- A pattern extends an available seed by at most d pins. This is the
size condition only. Consistency on an actual branch is witnessed by
a word satisfying its pins. -/
def WithinRadius (K : Input I → Prop) (t : DT I) (F : Face I) (d : ℕ) : Prop :=
  ∃ M : Face I, (M = ∅ ∨ ∃ i, ∃ B : Face I, ∃ a b, B.card ≤ height t ∧ Free i B ∧
    Seen K t.run i B a b ∧ M = common K t.run i B) ∧ M ⊆ F ∧ (F \ M).card ≤ d

theorem WithinRadius.grow {d e : ℕ} (s : WithinRadius K t F d) (le : d ≤ e) :
    WithinRadius K t F e := by
  obtain ⟨M,ok,sub,cost⟩ := s
  exact ⟨M,ok,sub,cost.trans le⟩

theorem WithinRadius.add {d : ℕ} (s : WithinRadius K t F d) (a : I × Bool) :
    WithinRadius K t (insert a F) (d + 1) := by
  obtain ⟨M,ok,sub,cost⟩ := s
  refine ⟨M,ok,sub.trans (Finset.subset_insert _ _),?_⟩
  have more : insert a F \ M ⊆ insert a (F \ M) := by
    intro b hb
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hb
    rcases Finset.mem_insert.mp mem with eq|h
    · exact Finset.mem_insert.mpr (.inl eq)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_sdiff.mpr ⟨h,out⟩))
  exact (Finset.card_le_card more).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right cost 1))

/-- The three invariants of a simulated route. The raw answers and Y
are retained, each mark has an earlier witness, and the face has a
bounded representation around an available seed. -/
structure History (K : Input I → Prop) (t u : DT I) (p : List (Frame I)) (Y F : Face I) :
    Prop where
  path : Route t p u
  pins : raw p ∪ Y ⊆ F
  held : Retained K t.run (raw p ∪ Y) p
  size : Y.card ≤ spent p
  radius : WithinRadius K t F (1 + 2 * spent p)

theorem History.start (K : Input I → Prop) (t : DT I) : History K t t [] ∅ ∅ :=
  ⟨.here _,by simp [raw],by simp [Retained],by simp,
    ∅,Or.inl rfl,Finset.Subset.refl _,by simp⟩

/-- Appending a mark needs a witness on the updated remembered pins,
before including the new answer to i. -/
theorem History.step (s : History K t (.ask i l r) p Y F) (b m : Bool)
    (keep : Y ⊆ Z) (size : Z.card ≤ Y.card + if m then 1 else 0)
    (sub : insert (i,b) (raw p ∪ Z) ⊆ G)
    (record : m = true → Free i (raw p ∪ Z) ∧ ¬ ∃ x y, Seen K t.run i (raw p ∪ Z) x y)
    (radius : WithinRadius K t G (1 + 2 * (spent p + if m then 1 else 0))) :
    History K t (child l r b) (extend p i l r b m) Z G := by
  refine ⟨s.path.append (.step b m (.here _)),?_,?_,?_,?_⟩
  · rwa [raw_extend,Finset.insert_union]
  · rw [raw_extend,Finset.insert_union]
    have old := s.held.mono ((Finset.union_subset_union (Finset.Subset.refl _) keep).trans
      (Finset.subset_insert (i,b) _))
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact old a h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨Finset.mem_insert_self _ _,fun yes =>
        ⟨_,Finset.subset_insert _ _,record yes⟩⟩
  · rw [spent_extend]
    exact size.trans (Nat.add_le_add_right s.size _)
  · rwa [spent_extend]

theorem History.skip (s : History K t (.ask i l r) p Y F) {b : Bool} (pin : (i,b) ∈ F) :
    History K t (child l r b) (extend p i l r b false) Y F :=
  s.step b false (Finset.Subset.refl _) (by simp)
    (Finset.insert_subset pin s.pins) (by simp) (by simpa using s.radius)

theorem History.miss (s : History K t (.ask i l r) p Y F) (free : Free i F)
    (none : ¬ ∃ x y, Seen K t.run i (raw p ∪ Y) x y) (b : Bool) :
    History K t (child l r b) (extend p i l r b true) Y (insert (i,b) F) :=
  s.step b true (Finset.Subset.refl _) (by simp) (Finset.insert_subset_insert _ s.pins)
    (fun _ => ⟨fun d h => free d (s.pins h),none⟩)
    ((s.radius.add (i,b)).grow (by simp only [if_true]; omega))

/-- Even the child after one last mark is within the table radius.
No precheck or nonconstancy of the child is needed for this bound. -/
theorem History.child_table {b m : Bool}
    (s : History K t u (extend p i l r b m) Y F) (parent : spent p ≤ height t) :
    WithinRadius K t F (2 * height t + 3) := by
  apply s.radius.grow
  rw [spent_extend]
  split <;> omega

/-- A word on the incoming face which agreed with all the seed pins
also fits the requested face after the successful branch forgets pins. -/
theorem History.fits_success (s : History K t u p Y F) {M : Face I} {b : Bool}
    (incoming : Fits F z) (agrees : Fits M z) (answer : z i = b) :
    Fits (insert (i,b) (M ∪ Y)) z := by
  refine fits_insert.mpr ⟨answer,?_⟩
  intro a ha
  rcases Finset.mem_union.mp ha with h|h
  · exact agrees a h
  · exact incoming a (s.pins (Finset.mem_union_right _ h))

/-- The same short seed works for both answers and for every possible
first disagreement. On failure, reinserting a conflicting pin that was
already fixed leaves the old face unchanged. -/
theorem History.choose (s : History K t (.ask i l r) p Y F) (fr : Fresh t)
    (edge : Seen K t.run i (raw p ∪ Y) x y) :
    ∃ B ⊆ raw p, B.card ≤ height t ∧ Free i B ∧ Seen K t.run i B x y ∧
      let M := common K t.run i B
      raw p ⊆ M ∧ Free i (M ∪ Y) ∧ Seen K t.run i (M ∪ Y) x y ∧
      (∀ b, History K t (child l r b) (extend p i l r b false) Y (insert (i,b) (M ∪ Y))) ∧
      (∀ j c d b, (j,d) ∈ M → c ≠ d →
        History K t (child l r b) (extend p i l r b true)
          (insert (j,c) Y) (insert (i,b) (insert (j,c) F))) := by
  obtain ⟨v,_,eq⟩ := s.path.lift fr (Occ.root l r)
  simp only [Occ.path,Finset.union_empty] at eq
  have seen : Seen K t.run i (v.path ∪ Y) x y := by rwa [eq]
  obtain ⟨sub,small,free,hit,cover,openBit,compatible⟩ := v.success fr (height_spec t i) seen
  rw [eq] at sub cover
  refine ⟨v.isolator,sub,small,free,hit,cover,openBit,compatible,?_,?_⟩
  · intro b
    apply s.step b false (Finset.Subset.refl _) (by simp)
      (Finset.insert_subset_insert _ (Finset.union_subset_union cover (Finset.Subset.refl _)))
      (by simp)
    let M := common K t.run i v.isolator
    have base : WithinRadius K t (M ∪ Y) Y.card := by
      refine ⟨M,Or.inr ⟨i,v.isolator,x,y,small,free,hit,rfl⟩,Finset.subset_union_left,
        Finset.card_le_card ?_⟩
      intro a ha
      obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp ha
      exact (Finset.mem_union.mp mem).resolve_left out
    apply (base.add (i,b)).grow
    have := s.size
    simp only [Bool.false_eq_true,if_false]
    omega
  · intro j c d b pin wrong
    apply s.step b true (Finset.subset_insert _ _) (Finset.card_insert_le _ _)
    · rw [Finset.union_insert]
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ s.pins)
    · intro _
      refine ⟨?_,?_⟩
      · intro e mem
        rw [Finset.union_insert] at mem
        rcases Finset.mem_insert.mp mem with atNew|atOld
        · have ne : i ≠ j := by
            rintro rfl
            exact openBit d (Finset.mem_union_left _ pin)
          exact ne (Prod.mk.inj atNew).1
        · exact edge.free e atOld
      · rw [← eq]
        exact v.failure pin wrong
    · apply ((s.radius.add (j,c)).add (i,b)).grow
      simp only [if_true]
      omega

/-- Whenever a nonconstant entry has passed its prechecks, both the
remembered pins and the marks fit the fork bound. -/
theorem History.bound {q : List I} (s : History K t u p Y F) (fr : Fresh t)
    (inc : Monotone t.run) (check : Prechecked K t.run F q z)
    (nd : q.Nodup) (coords : ∀ i, i ∈ q ↔ Free i F) (hz : Fits F z)
    (hx : Fits F x) (hy : Fits F y) (change : t.run x ≠ t.run y) :
    Y.card ≤ spent p ∧ spent p ≤ height t :=
  ⟨s.size,spent_bound s.path fr (s.held.mono s.pins) inc check nd coords hz hx hy change⟩

end Direct.Repetition.Mark
