import HypercentralImage

/-!
A self-contained collection argument. In an admissible group each
commutator of two square-one elements again has square one. If the
generators lie in a common finite upper-central term, successive
commutators eventually vanish. The construction gives a finite list
covering the group, without assuming a finiteness theorem.
-/

namespace UniversalInvolutionGroup.GroupLaws

variable (G : GroupLaws A)
local infixr:70 " * " => G.mul

inductive Positive (S : List A) : A → Prop where
  | one : Positive S G.one
  | snoc {x y} : Positive S x → y ∈ S → Positive S (x * y)

theorem positive_mem {S : List A} {x : A} (h : x ∈ S) : G.Positive S x := by
  have hh : G.Positive S (G.one * x) := .snoc .one h
  rwa [G.oneMul] at hh

theorem positive_mul {S : List A} {x y : A} (hx : G.Positive S x) (hy : G.Positive S y) :
    G.Positive S (x * y) := by
  induction hy with
  | one => rwa [G.mulOne]
  | snoc _ hs ih =>
    rw [← G.assoc]
    exact .snoc ih hs

theorem positive_mono {S T : List A} (inc : ∀ x ∈ S, x ∈ T)
    {x : A} (hx : G.Positive S x) : G.Positive T x := by
  induction hx with
  | one => exact .one
  | snoc _ hs ih => exact .snoc ih (inc _ hs)

theorem positive_conj {S T : List A} (normal : ∀ t ∈ T, ∀ s ∈ S, G.Positive T (G.comm t s))
    {x : A} (hx : G.Positive T x) {s : A} (hs : s ∈ S) : G.Positive T (G.conj x s) := by
  induction hx with
  | one =>
    rw [G.conj_one]
    exact .one
  | @snoc y z _ hz ih =>
    rw [G.conj_mul]
    have e : G.conj z s = z * G.comm z s := by
      change G.conj z s = z * (G.inv z * G.conj z s)
      rw [← G.assoc, G.mulInv, G.oneMul]
    rw [e]
    exact G.positive_mul ih (G.positive_mul (G.positive_mem hz) (normal _ hz _ hs))

theorem positive_comm {S T : List A} (normal : ∀ t ∈ T, ∀ s ∈ S, G.Positive T (G.comm t s))
    (basic : ∀ x ∈ S, ∀ y ∈ S, G.Positive T (G.comm x y)) {x : A} (hx : G.Positive S x)
    {s : A} (hs : s ∈ S) : G.Positive T (G.comm x s) := by
  induction hx with
  | one =>
    rw [G.comm_one_left]
    exact .one
  | snoc _ hy ih =>
    rw [G.comm_mul_left]
    exact G.positive_mul (G.positive_conj normal ih hy) (basic _ hy _ hs)

/-- Products of ordered sublists. No uniqueness is needed for finiteness. -/
def forms : List A → List A
  | [] => [G.one]
  | s :: S => let l := forms S; l ++ l.map (G.mul s)

theorem forms_one (S : List A) : G.one ∈ G.forms S := by
  induction S with
  | nil => exact List.mem_singleton_self _
  | cons s S ih => exact List.mem_append_left _ ih

theorem forms_pos {S : List A} {x : A} (hx : x ∈ G.forms S) : G.Positive S x := by
  induction S generalizing x with
  | nil =>
    simp only [forms, List.mem_singleton] at hx
    subst x
    exact .one
  | cons s S ih =>
    have incl (y : A) (hy : y ∈ S) : y ∈ s :: S := List.mem_cons_of_mem _ hy
    rcases List.mem_append.mp hx with h | h
    · exact G.positive_mono incl (ih h)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact G.positive_mul (G.positive_mem List.mem_cons_self)
        (G.positive_mono incl (ih hy))

theorem interchange (x y : A) : x * y = (y * x) * G.comm x y := by
  unfold comm
  have can (a b : A) : a * G.inv a * b = b := by
    rw [← G.assoc, G.mulInv, G.oneMul]
  simp only [G.assoc, can]

theorem forms_step {S T : List A} (sq : ∀ s ∈ S, square G.mul s = G.one)
    (normal : ∀ t ∈ T, ∀ s ∈ S, G.Positive T (G.comm t s))
    (basic : ∀ x ∈ S, ∀ y ∈ S, G.Positive T (G.comm x y))
    {r s : A} (hr : r ∈ G.forms S) (hs : s ∈ S) :
    ∃ u v, u ∈ G.forms S ∧ G.Positive T v ∧ r * s = u * v := by
  induction S generalizing r with
  | nil => simp at hs
  | cons a S ih =>
    have incl (x : A) (hx : x ∈ S) : x ∈ a :: S := List.mem_cons_of_mem _ hx
    have frm (x : A) (hx : x ∈ G.forms S) : a * x ∈ G.forms (a :: S) :=
      List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have small (x : A) (hx : x ∈ G.forms S) (mem : s ∈ S) :=
      ih (fun z hz => sq z (incl _ hz))
        (fun t ht z hz => normal _ ht _ (incl _ hz))
        (fun y hy z hz => basic _ (incl _ hy) _ (incl _ hz)) hx mem
    rcases List.mem_append.mp hr with h | h
    · rcases List.mem_cons.mp hs with e | mem
      · subst s
        exact ⟨_, _, frm r h, G.positive_comm normal basic
          (G.positive_mono incl (G.forms_pos h)) List.mem_cons_self, G.interchange _ _⟩
      · obtain ⟨u, v, hu, hv, e⟩ := small _ h mem
        exact ⟨u, v, List.mem_append_left _ hu, hv, e⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      rcases List.mem_cons.mp hs with e | mem
      · subst s
        refine ⟨x, _, List.mem_append_left _ hx, G.positive_comm normal basic
          (G.positive_mono incl (G.forms_pos hx)) List.mem_cons_self, ?_⟩
        rw [G.assoc, G.interchange x a, ← G.assoc a, ← G.assoc a,
          show a * a = G.one from sq a List.mem_cons_self, G.oneMul]
      · obtain ⟨u, v, hu, hv, e⟩ := small _ hx mem
        exact ⟨_, v, frm u hu, hv, by rw [G.assoc, e, G.assoc]⟩

theorem collect {S T : List A} (sq : ∀ s ∈ S, square G.mul s = G.one)
    (normal : ∀ t ∈ T, ∀ s ∈ S, G.Positive T (G.comm t s))
    (basic : ∀ x ∈ S, ∀ y ∈ S, G.Positive T (G.comm x y))
    {x : A} (hx : G.Positive S x) :
    ∃ r t, r ∈ G.forms S ∧ G.Positive T t ∧ x = r * t := by
  induction hx with
  | one => exact ⟨G.one, G.one, G.forms_one S, .one, (G.mulOne _).symm⟩
  | @snoc y z _ hz ih =>
    obtain ⟨r, t, hr, ht, rfl⟩ := ih
    obtain ⟨u, v, hu, hv, e⟩ := G.forms_step sq normal basic hr hz
    refine ⟨u, _, hu, G.positive_mul hv (G.positive_conj normal ht hz), ?_⟩
    rw [← G.assoc u, ← e]
    unfold conj
    rw [G.assoc r z, ← G.assoc z, G.mulInv, G.oneMul, G.assoc]

def descendants (S : List A) : Nat → A → List A
  | 0, x => [x]
  | n+1, x => x :: S.flatMap (fun s => descendants S n (G.comm x s))

theorem descendant_root (S : List A) (n : Nat) (x : A) : x ∈ G.descendants S n x := by
  cases n with
  | zero => exact List.mem_singleton_self _
  | succ => exact List.mem_cons_self

theorem descendant_step {S : List A} {n : Nat} {x y : A} (hx : G.UpperTerm n x)
    (hy : y ∈ G.descendants S n x) {s : A} (hs : s ∈ S) :
    G.comm y s = G.one ∨ G.comm y s ∈ G.descendants S n x := by
  induction n generalizing x with
  | zero =>
    simp only [descendants, List.mem_singleton] at hy
    rw [hy, show x = G.one from hx, G.comm_one_left]
    exact Or.inl rfl
  | succ n ih =>
    rw [descendants] at hy ⊢
    rcases List.mem_cons.mp hy with rfl | h
    · exact Or.inr (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨s, hs, G.descendant_root _ _ _⟩))
    obtain ⟨t, ht, he⟩ := List.mem_flatMap.mp h
    rcases ih (hx t) he with e | e
    · exact Or.inl e
    · exact Or.inr (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, ht, e⟩))

def tails (S : List A) (n : Nat) : List A :=
  S.flatMap (fun x => S.flatMap (fun y => G.descendants S n (G.comm x y)))

theorem finite_step {S : List A} {n : Nat} (sq : ∀ s ∈ S, square G.mul s = G.one)
    (ht : ∀ s ∈ S, G.UpperTerm (n+1) s)
    (h : ∃ l : List A, ∀ x, G.Positive (G.tails S n) x → x ∈ l) :
    ∃ l : List A, ∀ x, G.Positive S x → x ∈ l := by
  let T := G.tails S n
  have basic (x : A) (hx : x ∈ S) (y : A) (hy : y ∈ S) : G.Positive T (G.comm x y) :=
    G.positive_mem (List.mem_flatMap.mpr ⟨x,hx,
      List.mem_flatMap.mpr ⟨y,hy,G.descendant_root _ _ _⟩⟩)
  have normal (t : A) (ht' : t ∈ T) (s : A) (hs : s ∈ S) : G.Positive T (G.comm t s) := by
    obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp ht'
    obtain ⟨y, hy, hv⟩ := List.mem_flatMap.mp he
    rcases G.descendant_step (ht x hx y) hv hs with e | e
    · rw [e]
      exact .one
    · exact G.positive_mem (List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,e⟩⟩)
  obtain ⟨l, hl⟩ := h
  refine ⟨(G.forms S).flatMap (fun r => l.map (G.mul r)), ?_⟩
  intro x hx
  obtain ⟨r, t, hr, ht', rfl⟩ := G.collect sq normal basic hx
  exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨t,hl _ ht',rfl⟩⟩

end UniversalInvolutionGroup.GroupLaws

namespace UniversalInvolutionGroup.Model

variable (M : Model k A)

theorem comm_square_mem {x y : A} (hx : square M.mul x = M.one)
    (hy : square M.mul y = M.one) : square M.mul (M.groupLaws.comm x y) = M.one := by
  rw [M.groupLaws.comm_eq_square hx hy]
  exact M.pair x y hx hy

theorem descendant_bounds {S : List A} (sq : ∀ s ∈ S, square M.mul s = M.one)
    {n : Nat} {x y : A} (hx : M.groupLaws.UpperTerm n x) (hx' : square M.mul x = M.one)
    (hy : y ∈ M.groupLaws.descendants S n x) : M.groupLaws.UpperTerm n y ∧ square M.mul y = M.one := by
  induction n generalizing x with
  | zero =>
    simp only [GroupLaws.descendants, List.mem_singleton] at hy
    subst y
    exact ⟨hx, hx'⟩
  | succ n ih =>
    rw [GroupLaws.descendants] at hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact ⟨hx, hx'⟩
    obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp h
    have b := ih (hx s) (M.comm_square_mem hx' (sq _ hs)) he
    exact ⟨M.groupLaws.upper_step b.1, b.2⟩

theorem finite_positive (n : Nat) (S : List A) (sq : ∀ s ∈ S, square M.mul s = M.one)
    (ht : ∀ s ∈ S, M.groupLaws.UpperTerm n s) :
    ∃ l : List A, ∀ x, M.groupLaws.Positive S x → x ∈ l := by
  induction n generalizing S with
  | zero =>
    refine ⟨[M.groupLaws.one], ?_⟩
    intro x hx
    induction hx with
    | one => exact List.mem_singleton_self _
    | @snoc y z _ hz ih =>
      rw [show z = M.groupLaws.one from ht z hz, M.groupLaws.mulOne]
      exact ih
  | succ n ih =>
    apply M.groupLaws.finite_step sq ht
    have lower (t : A) (h : t ∈ M.groupLaws.tails S n) : M.groupLaws.UpperTerm n t ∧ square M.mul t = M.one := by
      obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp h
      obtain ⟨y, hy, hv⟩ := List.mem_flatMap.mp he
      exact M.descendant_bounds sq (ht x hx y) (M.comm_square_mem (sq _ hx) (sq _ hy)) hv
    exact ih _ (fun t h => (lower t h).2) (fun t h => (lower t h).1)

end UniversalInvolutionGroup.Model

namespace UniversalInvolutionGroup.ColourDescent

theorem finite_of_collapse (h : ∀ z, z = reduction.G.one) :
    ∃ l : List G4, ∀ x, x ∈ l := by
  obtain ⟨n, hn⟩ := nilpotent_of_collapse h
  let S : List G4 := ([0,1,2,3] : List Mark).map gen
  have sq (s : G4) (hs : s ∈ S) : square mul s = one := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
    exact (canonical 4).genSq i
  obtain ⟨l, hl⟩ := (canonical 4).finite_positive n S sq (fun t _ => hn t)
  refine ⟨l, fun x => hl _ ?_⟩
  refine induction_on_marks (U.Positive S) .one ?_ x
  intro y i hy
  exact .snoc hy (List.mem_map.mpr ⟨i, (by decide : ∀ j : Mark, j ∈ [0,1,2,3]) i, rfl⟩)

end UniversalInvolutionGroup.ColourDescent
