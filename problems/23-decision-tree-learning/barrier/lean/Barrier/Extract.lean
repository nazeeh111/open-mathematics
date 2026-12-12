import Barrier.Public

/-! A certificate finder. It processes one point per leaf, including
inconsistent leaves, and checks the path actually taken by that point.
For each event the verifier scans the public row tables independently,
counts forced exceptions and checks auxiliary pins. -/

open Finset

namespace UniformBarrier

variable {I : Type} [DecidableEq I]

namespace Tree

/-- An outer query overwrites the representative of a deeper occurrence.
Only the actual path on the resulting input will be used. -/
def reps : Tree I → List (Input I)
  | .leaf _ => [fun _ => false]
  | .ask i l r =>
      l.reps.map (fun x => Function.update x i false) ++
      r.reps.map (fun x => Function.update x i true)

theorem reps_count (t : Tree I) : t.reps.length = t.leaves := by
  induction t
  all_goals simp_all [reps, leaves]

theorem reps_cover (t : Tree I) (x : Input I) :
    ∃ y ∈ t.reps, Agrees (t.tested x) y x := by
  induction t with
  | leaf v => exact ⟨fun _ => false, by simp [reps], by simp [tested, Agrees]⟩
  | ask i l r hl hr =>
    cases h : x i
    all_goals simp only [reps, tested, h, List.mem_append, List.mem_map, Bool.false_eq_true, if_false, if_true]
    · obtain ⟨y,hy,agree⟩ := hl
      refine ⟨Function.update y i false, Or.inl ⟨y,hy,rfl⟩, ?_⟩
      intro j hj
      by_cases he : j = i
      · subst j
        exact (Function.update_self _ _ _).trans h.symm
      · simpa [he] using agree j ((mem_insert.mp hj).resolve_left he)
    · obtain ⟨y,hy,agree⟩ := hr
      refine ⟨Function.update y i true, Or.inr ⟨y,hy,rfl⟩, ?_⟩
      intro j hj
      by_cases he : j = i
      · subst j
        exact (Function.update_self _ _ _).trans h.symm
      · simpa [he] using agree j ((mem_insert.mp hj).resolve_left he)

theorem follow (t : Tree I) (x y : Input I) (a : Agrees (t.tested x) y x) :
    t.run y = t.run x ∧ t.tested y = t.tested x := by
  induction t with
  | leaf v => exact ⟨rfl,rfl⟩
  | ask i l r hl hr =>
    have hi : y i = x i := a i (by simp [tested])
    cases h : x i
    all_goals simp only [run, tested, hi, h, Bool.false_eq_true, if_false, if_true] at a ⊢
    · obtain ⟨h₁,h₂⟩ := hl (fun j hj => a j (mem_insert_of_mem hj))
      exact ⟨h₁, congrArg (insert i) h₂⟩
    · obtain ⟨h₁,h₂⟩ := hr (fun j hj => a j (mem_insert_of_mem hj))
      exact ⟨h₁, congrArg (insert i) h₂⟩

end Tree

namespace System

variable {R J E : Type} [DecidableEq R] [DecidableEq E] {b : ℕ}

abbrev Cube (R E : Type) (b : ℕ) := Input (Wire R E b)

/-- Does a proposed word extend the pins on this row? -/
def fits (P : Finset (Wire R E b)) (x : Cube R E b) (r : R) (w : Input (Block b)) : Bool :=
  decide (∀ i : Block b, Sum.inl (r,i) ∈ P → w i = word x r i)

variable (G : System R J E b) (χ : Input (Block b) → Color b)
  (base : Color b → Input (Block b)) (h : ℕ)

/-- A row needs an exception precisely when its canonical word fails. -/
def forced (j : J) (P : Finset (Wire R E b)) (x : Cube R E b) : Finset R :=
  (G.members j).filter fun r => fits P x r (base (G.color j r)) = false

def possible (j : J) (P : Finset (Wire R E b)) (x : Cube R E b) : Bool :=
  decide ((∀ r ∈ G.members j, ∃ w : Input (Block b),
      χ w = G.color j r ∧ fits P x r w = true) ∧
    (G.forced base j P x).card ≤ h ∧
    ∀ e ∈ G.aux j, Sum.inr e ∈ P → x (.inr e) = G.value j e)

theorem possible_of_pass {j : J} {P : Finset (Wire R E b)} {x y : Cube R E b}
    (hit : G.Pass χ base h j y) (pinned : Agrees P y x) :
    G.possible χ base h j P x = true := by
  have row : ∀ r, fits P x r (word y r) = true := by
    intro r
    apply decide_eq_true
    exact fun i hi => pinned _ hi
  unfold possible
  apply decide_eq_true
  refine ⟨fun r hr => ⟨word y r, hit.1 r hr, row r⟩, ?_, ?_⟩
  · apply le_trans _ hit.2.1
    apply card_le_card
    intro r hr
    obtain ⟨member,conflict⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨member,?_⟩
    intro eq
    rw [← eq,row] at conflict
    contradiction
  exact fun e he hp => (pinned _ hp).symm.trans (hit.2.2 e he)

theorem pass_of_possible (normal : ∀ u, χ (base u) = u)
    {j : J} {P : Finset (Wire R E b)} {x : Cube R E b}
    (ok : G.possible χ base h j P x = true) :
    ∃ y, Agrees P y x ∧ G.Pass χ base h j y := by
  unfold possible at ok
  obtain ⟨row,cost,pins⟩ := of_decide_eq_true ok
  let a := fun r => base (G.color j r)
  have ready : ∀ r, ∃ w : Input (Block b), fits P x r w = true ∧
      (r ∈ G.members j → χ w = G.color j r) ∧
      (r ∈ G.members j → w ≠ a r → r ∈ G.forced base j P x) := by
    intro r
    by_cases m : r ∈ G.members j
    · by_cases eq : fits P x r (a r) = true
      · exact ⟨a r,eq,fun _ => normal _,fun _ ne => (ne rfl).elim⟩
      obtain ⟨w,c,hw⟩ := row r m
      exact ⟨w,hw,fun _ => c,fun _ _ => mem_filter.mpr ⟨m, by simpa [a] using eq⟩⟩
    refine ⟨word x r, ?_, fun bad => (m bad).elim, fun bad => (m bad).elim⟩
    simp [fits]
  choose w hw using ready
  let y : Cube R E b := Sum.elim (fun z => w z.1 z.2)
    (fun e => if e ∈ G.aux j then G.value j e else x (.inr e))
  refine ⟨y,?_,?_,?_,?_⟩
  · rintro (⟨r,i⟩|e) hp
    · have hwi := (hw r).1
      exact of_decide_eq_true hwi i hp
    by_cases he : e ∈ G.aux j
    · exact (if_pos he).trans (pins e he hp).symm
    · exact if_neg he
  · exact fun r hr => (hw r).2.1 hr
  · apply le_trans _ cost
    apply card_le_card
    intro r hr
    obtain ⟨hm, diff⟩ := mem_filter.mp hr
    exact (hw r).2.2 hm diff
  exact fun e he => if_pos he

variable [Fintype J]

/-- The test used on a path of the purported hypothesis. -/
def clean (P : Finset (Wire R E b)) (x : Cube R E b) : Bool :=
  decide (∀ j, G.possible χ base h j P x = false)

theorem clean_iff (normal : ∀ u, χ (base u) = u)
    (P : Finset (Wire R E b)) (x : Cube R E b) :
    G.clean χ base h P x = true ↔ ∀ y, Agrees P y x → G.check χ base h y = false := by
  rw [check_eq]
  simp only [clean, decide_eq_true_eq]
  constructor
  · intro hc y hy
    by_contra! bad
    obtain ⟨j,hj⟩ := (G.oracle_spec χ base h y).mp (by simpa using bad)
    exact Bool.noConfusion ((hc j).symm.trans (G.possible_of_pass χ base h hj hy))
  intro hf j
  by_contra! miss
  obtain ⟨y,hy,hit⟩ := G.pass_of_possible χ base h normal (by simpa using miss : G.possible χ base h j P x = true)
  have hz := (G.oracle_spec χ base h y).mpr ⟨j,hit⟩
  exact Bool.noConfusion (hz.symm.trans (hf y hy))

/-- The output consists of representatives. The certificate at y pins
exactly the coordinates of t.tested y to their values in y. -/
def search (t : Tree (Wire R E b)) (D : ℕ) : List (Cube R E b) :=
  t.reps.filter fun y => !t.run y && decide ((t.tested y).card ≤ D) &&
    G.clean χ base h (t.tested y) y

theorem mem_search (normal : ∀ u, χ (base u) = u)
    (t : Tree (Wire R E b)) (D : ℕ) (y : Cube R E b) :
    y ∈ G.search χ base h t D ↔ y ∈ t.reps ∧ t.run y = false ∧
      (t.tested y).card ≤ D ∧ ∀ z, Agrees (t.tested y) z y → G.check χ base h z = false := by
  simp [search, clean_iff _ _ _ _ normal, and_assoc]

theorem found_iff (normal : ∀ u, χ (base u) = u) (t : Tree (Wire R E b)) (D : ℕ) :
    (∃ y, y ∈ G.search χ base h t D) ↔ Exposes t (G.check χ base h) D := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y, ((G.mem_search χ base h normal t D y).mp hy).2⟩
  rintro ⟨x,zero,cap,allzero⟩
  obtain ⟨y,hy,same⟩ := t.reps_cover x
  obtain ⟨run,test⟩ := t.follow x y same
  refine ⟨y, (G.mem_search χ base h normal t D y).mpr ?_⟩
  rw [run,test]
  refine ⟨hy,zero,cap,?_⟩
  intro z hz
  exact allzero z (fun i hi => (hz i hi).trans (same i hi))

theorem local_ones {W : ℕ} (size : ∀ j, (G.support j).card ≤ W) :
    LocalOnes (G.check χ base h) W := by
  rw [check_eq]
  intro x hx
  obtain ⟨j,hj⟩ := (G.oracle_spec χ base h _).mp hx
  refine ⟨G.support j,size j,?_⟩
  intro z hz
  exact (G.oracle_spec χ base h _).mpr ⟨j, G.transfer χ base hj hz⟩

theorem extract [Fintype R] [Fintype E] {D W : ℕ}
    (normal : ∀ u, χ (base u) = u) (size : ∀ j, (G.support j).card ≤ W)
    (zeros : Fintype.card (Cube R E b) ≤
      2 * (univ.filter fun x => G.check χ base h x = false).card)
    (t : Tree (Wire R E b)) (small : 4 * t.leaves ≤ 2^D)
    (good : 4 * (univ.filter fun x => (t.run x != G.check χ base h x) = true).card * 2^W <
      Fintype.card (Cube R E b)) : ∃ y, y ∈ G.search χ base h t D := by
  apply (G.found_iff χ base h normal t D).mpr
  exact shallow_certificate (G.local_ones χ base h size) zeros t small good

theorem no_result {D W : ℕ} (normal : ∀ u, χ (base u) = u)
    (density : DenseOne (G.check χ base h) D W)
    (t : Tree (Wire R E b)) : G.search χ base h t D = [] := by
  by_contra contradiction
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ contradiction
  exact density.reject t ((G.found_iff χ base h normal t D).mp ⟨y,hy⟩)

end System
end UniformBarrier
