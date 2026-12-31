import Std

/-!
Checked orders for the mixed wedge construction.

A visit records an order and a separate inventory. Walks may start
and end at the same cell when they have length one. Concatenation is
on lists, and the final permutation and no-repetition statements refer
to the actual cell lists. Geometry and the existence of a wedge return
are separate arguments.
-/

namespace CornerRoutes

universe u v

inductive Walk {A : Type u} (E : A → A → Prop) : A → A → List A → Prop where
  | single (a : A) : Walk E a a [a]
  | next {a b c : A} {s : List A} :
      E a b → Walk E b c s → Walk E a c (a :: s)

variable {A : Type u} {B : Type v}

theorem Walk.join {E : A → A → Prop} {a b c d : A} {s t : List A}
    (h : Walk E a b s) (e : E b c) (k : Walk E c d t) :
    Walk E a d (s ++ t) := by
  induction h with
  | single x => exact .next e k
  | next g _ ih => exact .next g (ih e)

structure Visit (A : Type u) where
  first : A
  last : A
  order : List A
  cells : List A

def Valid (E : A → A → Prop) (w : Visit A) : Prop :=
  Walk E w.first w.last w.order ∧ w.order.Perm w.cells ∧ w.cells.Nodup

def Apart (s t : List A) : Prop := ∀ i ∈ s, ∀ j ∈ t, i ≠ j

def single (a : A) : Visit A := ⟨a, a, [a], [a]⟩

def join (U V : Visit A) : Visit A :=
  ⟨U.first, V.last, U.order ++ V.order, U.cells ++ V.cells⟩

theorem singleValid (E : A → A → Prop) (a : A) : Valid E (single a) :=
  ⟨.single _, .refl _, by simp [single]⟩

theorem joinValid {E : A → A → Prop} {U V : Visit A}
    (hu : Valid E U) (hv : Valid E V) (edge : E U.last V.first)
    (sep : Apart U.cells V.cells) : Valid E (join U V) := by
  refine ⟨hu.1.join edge hv.1, hu.2.1.append hv.2.1, ?_⟩
  exact List.pairwise_append.mpr ⟨hu.2.2, hv.2.2, sep⟩

/-- Concatenate disjoint replacement intervals in the prescribed order.
    The relation on old visits may contain just the transitions used. -/
theorem expand {E : A → A → Prop} {F : B → B → Prop}
    {s : Visit A} (h : Valid E s) (w : A → Visit B)
    (visits : ∀ i, Valid F (w i))
    (edges : ∀ {i j}, E i j → F (w i).last (w j).first)
    (separate : ∀ {i j}, i ≠ j → Apart (w i).cells (w j).cells) :
    Valid F ⟨(w s.first).first, (w s.last).last,
      s.order.flatMap (fun i => (w i).order), s.cells.flatMap (fun i => (w i).cells)⟩ := by
  have trace : ∀ {a b l}, Walk E a b l →
      Walk F (w a).first (w b).last (l.flatMap (fun i => (w i).order)) := by
    intro a b l p
    induction p with
    | single i => simpa using (visits i).1
    | @next i j k t e _ ih => exact (visits i).1.join (edges e) ih
  have perm : ∀ l : List A,
      (l.flatMap (fun i => (w i).order)).Perm (l.flatMap (fun i => (w i).cells)) := by
    intro l
    induction l with
    | nil => exact .refl _
    | cons i _ ih => exact (visits i).2.1.append ih
  refine ⟨trace h.1, (perm s.order).trans (List.Perm.flatMap_right _ h.2.1), ?_⟩
  exact List.pairwise_flatMap.mpr
    ⟨fun i _ => (visits i).2.2, h.2.2.imp (fun e => separate e)⟩

theorem close {E : A → A → Prop} {F : B → B → Prop}
    {s : Visit A} (h : Valid E s) (back : E s.last s.first) (w : A → Visit B)
    (visits : ∀ i, Valid F (w i))
    (edges : ∀ {i j}, E i j → F (w i).last (w j).first)
    (separate : ∀ {i j}, i ≠ j → Apart (w i).cells (w j).cells) :
    Valid F ⟨(w s.first).first, (w s.last).last,
      s.order.flatMap (fun i => (w i).order), s.cells.flatMap (fun i => (w i).cells)⟩ ∧
    F (w s.last).last (w s.first).first :=
  ⟨expand h w visits edges separate, edges back⟩

/- Local cells have four labels in increasing order.
   p = 0, x = 1, y = 2, z = 3, a = 4, c = 5. -/

abbrev Cell := List Nat
abbrev Face := List Nat

def Tet (t : Cell) := t.length = 4 ∧ t.Pairwise (· < ·)
abbrev Owns (t : Cell) (f : Face) := f.length = 3 ∧ f.Nodup ∧ ∀ i ∈ f, i ∈ t
def Adjacent (s t : Cell) := ∃ f, Owns s f ∧ Owns t f

def Passage (f g : Face) (U : Visit Cell) :=
  Valid Adjacent U ∧ (∀ t ∈ U.cells, Tet t) ∧ Owns U.first f ∧ Owns U.last g

/-- The two unblocked cases, the three-sector opening, the charged
    corner with a strict or flat lift, and the straight-angle case. -/
inductive Move where
  | direct | directFlat | three | strict | boundary | straight

def entry : Move → Face
  | .direct | .directFlat => [0,1,4]
  | .three => [0,3,4]
  | _ => [0,3,5]

def exitFace : Face := [0,2,4]

def headCell : Move → Cell
  | .direct | .directFlat | .three => [0,1,3,4]
  | _ => [0,3,4,5]

def tailVisit : Move → Visit Cell
  | .direct => ⟨[1,2,3,4], [0,2,3,4],
      [[1,2,3,4], [0,2,3,4]], [[0,2,3,4], [1,2,3,4]]⟩
  | .directFlat => single [0,2,3,4]
  | .three => ⟨[0,1,2,3], [0,1,2,4],
      [[0,1,2,3], [0,1,2,4]], [[0,1,2,3], [0,1,2,4]]⟩
  | .strict => ⟨[1,3,4,5], [0,1,2,4],
      [[1,3,4,5], [0,1,3,4], [0,1,2,3], [0,1,2,4]],
      [[0,1,2,3], [0,1,2,4], [0,1,3,4], [1,3,4,5]]⟩
  | .boundary => ⟨[0,1,3,4], [0,1,2,4],
      [[0,1,3,4], [0,1,2,3], [0,1,2,4]],
      [[0,1,2,3], [0,1,2,4], [0,1,3,4]]⟩
  | .straight => ⟨[1,3,4,5], [0,2,3,4],
      [[1,3,4,5], [1,2,3,4], [0,2,3,4]],
      [[0,2,3,4], [1,2,3,4], [1,3,4,5]]⟩

def core (m : Move) := join (single (headCell m)) (tailVisit m)

private theorem common {s t : Cell}
    (h : Owns s (s.filter (fun i => i ∈ t)) ∧ Owns t (s.filter (fun i => i ∈ t))) :
    Adjacent s t := ⟨_, h⟩

private theorem step {a b c : Cell} {s : List Cell}
    (e : Adjacent a b) (h : Walk Adjacent b c (b :: s)) :
    Walk Adjacent a c (a :: b :: s) := Walk.next e h

private theorem inventory (m : Move) :
    (tailVisit m).order.Perm (tailVisit m).cells := by
  cases m
  · exact .swap _ _ _
  · exact .refl _
  · exact .refl _
  · exact (List.Perm.swap _ _ _).trans (List.perm_append_comm
      (l₁ := [[0,1,3,4],[1,3,4,5]]) (l₂ := [[0,1,2,3],[0,1,2,4]]))
  · exact List.perm_append_comm (l₁ := [[0,1,3,4]]) (l₂ := [[0,1,2,3],[0,1,2,4]])
  · exact List.reverse_perm [[0,2,3,4],[1,2,3,4],[1,3,4,5]]

private theorem tails (m : Move) : Valid Adjacent (tailVisit m) := by
  refine ⟨?_, inventory m, ?_⟩
  case refine_2 => cases m <;> decide +kernel
  cases m
  all_goals simp only [tailVisit, single]
  all_goals repeat' first
    | exact Walk.single _
    | refine step (common (by decide +kernel)) ?_

theorem corePassage (m : Move) : Passage (entry m) exitFace (core m) := by
  refine ⟨joinValid (singleValid _ _) (tails m) ?_ ?_, ?_, ?_, ?_⟩
  · cases m <;> exact common (by decide +kernel)
  · cases m <;> unfold Apart <;> decide +kernel
  · cases m <;> unfold Tet <;> decide +kernel
  · cases m <;> decide +kernel
  · cases m <;> decide +kernel

def detour (m : Move) (U : Visit Cell) :=
  join (single (headCell m)) (join U (tailVisit m))

/-- The two supplied contacts of any disjoint return give the two
    incidences needed to splice it into the strict or straight walk. -/
theorem withReturn {m : Move} (use : m = .strict ∨ m = .straight)
    {U : Visit Cell} (h : Passage [0,4,5] [1,4,5] U)
    (sep : Apart (core m).cells U.cells) :
    Passage (entry m) exitFace (detour m U) := by
  have hp := corePassage m
  have inp : Owns (headCell m) [0,4,5] := by
    rcases use with rfl | rfl <;> decide +kernel
  have out : Owns (tailVisit m).first [1,4,5] := by
    rcases use with rfl | rfl <;> decide +kernel
  have head := singleValid Adjacent (headCell m)
  have rest := joinValid h.1 (tails m) ⟨_, h.2.2.2, out⟩
      (fun i hi j hj => (sep j (List.mem_append_right _ hj) i hi).symm)
  refine ⟨joinValid head rest ⟨_, inp, h.2.2.1⟩ ?_, ?_, hp.2.2⟩
  · intro i hi j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact sep i (List.mem_append_left _ hi) j hj
    · have q := List.pairwise_append.mp hp.1.2.2
      exact q.2.2 i hi j hj
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact hp.2.1 i (List.mem_append_left _ hi)
    · rcases List.mem_append.mp hi with hi | hi
      · exact h.2.1 i hi
      · exact hp.2.1 i (List.mem_append_right _ hi)

end CornerRoutes

#print axioms CornerRoutes.corePassage
#print axioms CornerRoutes.withReturn
#print axioms CornerRoutes.expand
#print axioms CornerRoutes.close
