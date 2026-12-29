import PCCover

/-!
Universal property and normal forms on a suffix of an ordered
involutory presentation. Only the suffix generators are constrained.
-/

namespace UniversalInvolutionGroup.PC

variable {n : Nat}

structure Hom (G : GroupLaws A) (K : GroupLaws B) where
  toFun : A → B
  one : toFun G.one = K.one
  mul : ∀ x y, toFun (G.mul x y) = K.mul (toFun x) (toFun y)

variable {G : GroupLaws A} {K : GroupLaws B}

theorem Hom.inv (f : Hom G K) (x : A) : f.toFun (G.inv x) = K.inv (f.toFun x) := by
  apply Eq.symm
  apply K.inverse_unique
  rw [← f.mul, G.mulInv, f.one]

theorem Hom.on_eval (f : Hom G K) {g : Fin n → A} {k : Fin n → B}
    {l : List (Fin n)} (h : ∀ j ∈ l, f.toFun (g j) = k j) :
    f.toFun (eval G g l) = eval K k l := by
  induction l with
  | nil => exact f.one
  | cons j l ih =>
    change f.toFun (G.mul (g j) (eval G g l)) = K.mul (k j) (eval K k l)
    rw [f.mul, h j List.mem_cons_self, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

def Hom.compose {L : GroupLaws C} (a : Hom K L) (b : Hom G K) : Hom G L where
  toFun x := a.toFun (b.toFun x)
  one := by rw [b.one, a.one]
  mul := by intro x y; rw [b.mul, a.mul]

def Hom.identity (G : GroupLaws A) : Hom G G := ⟨id,rfl,fun _ _ => rfl⟩

def Hom.conjugate (G : GroupLaws A) (x : A) : Hom G G :=
  ⟨fun g => G.conj g x,G.conj_one x,fun u v => G.conj_mul u v x⟩

def indices (n s : Nat) (c : Fin n → Bool) :=
  ((List.finRange n).drop s).filter c

def normal (G : GroupLaws A) (g : Fin n → A) (s : Nat) (c : Fin n → Bool) :=
  eval G g (indices n s c)

theorem active {s : Nat} {c : Fin n → Bool} {j : Fin n} (h : j ∈ indices n s c) :
    s ≤ j.val := in_suffix.mp (List.mem_filter.mp h).1

theorem restrict_code {s : Nat} (g : Fin n → A) {c d : Fin n → Bool}
    (h : ∀ j : Fin n, s ≤ j.val → c j = d j) :
    normal G g s c = normal G g s d := by
  have filt (l : List (Fin n)) (hl : ∀ j ∈ l, s ≤ j.val) :
      l.filter c = l.filter d := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.filter_cons, List.filter_cons, h _ (hl a List.mem_cons_self),
        ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))]
  exact congrArg (eval G g) (filt _ (fun _ hj => in_suffix.mp hj))

structure Valid (D : Data n) (s : Nat) (G : GroupLaws A) (g : Fin n → A) : Prop where
  sq : ∀ i : Fin n, s ≤ i.val → square G.mul (g i) = G.one
  row : ∀ i j : Fin n, s ≤ j.val → j < i → G.comm (g i) (g j) = repr G g (D.tail i j)

structure Segment (D : Data n) (s : Nat) (A : Type) where
  G : GroupLaws A
  g : Fin n → A
  valid : Valid D s G g
  spans : ∀ x : A, ∃ c, normal G g s c = x
  unique : ∀ c d, normal G g s c = normal G g s d → ∀ i : Fin n, s ≤ i.val → c i = d i
  universal : ∀ {B : Type} (K : GroupLaws B) (k : Fin n → B), Valid D s K k →
    ∃ f : Hom G K, ∀ i : Fin n, s ≤ i.val → f.toFun (g i) = k i

theorem Segment.determine {D : Data n} {s : Nat} (S : Segment D s A) {B : Type}
    {K : GroupLaws B} (f g : Hom S.G K)
    (h : ∀ i : Fin n, s ≤ i.val → f.toFun (S.g i) = g.toFun (S.g i)) (x : A) :
    f.toFun x = g.toFun x := by
  obtain ⟨c, rfl⟩ := S.spans x
  exact (f.on_eval (k := fun i => g.toFun (S.g i)) (fun _ hj => h _ (active hj))).trans
    (g.on_eval (fun _ _ => rfl)).symm

def twist (D : Data n) (G : GroupLaws A) (g : Fin n → A) (i j : Fin n) : A :=
  G.mul (g j) (repr G g (D.tail j i))

/-- The two consistency tests for adjoining generator i. -/
structure Stable (D : Data n) (i : Fin n) : Prop where
  valid : ∀ {A : Type} (G : GroupLaws A) (g : Fin n → A), Valid D (i.val+1) G g →
    Valid D (i.val+1) G (twist D G g i)
  twice : ∀ {A : Type} (G : GroupLaws A) (g : Fin n → A), Valid D (i.val+1) G g →
    ∀ j : Fin n, i < j → twist D G (twist D G g i) i j = g j

theorem Hom.on_twist {D : Data n} (strict : Strict D) {i j : Fin n} (he : i < j)
    (f : Hom G K) {g : Fin n → A} {k : Fin n → B}
    (h : ∀ t : Fin n, i.val+1 ≤ t.val → f.toFun (g t) = k t) :
    f.toFun (twist D G g i j) = twist D K k i j := by
  unfold twist
  rw [f.mul, h j he]
  apply congrArg
  exact f.on_eval (fun t ht => h t (Nat.le_trans he (Nat.le_of_lt (strict j i he t ht))))

theorem Segment.action {D : Data n} {i : Fin n} (S : Segment D (i.val+1) A)
    (strict : Strict D) (ok : Stable D i) :
    ∃ f : Hom S.G S.G, (∀ j : Fin n, i < j → f.toFun (S.g j) = twist D S.G S.g i j) ∧
      ∀ x, f.toFun (f.toFun x) = x := by
  obtain ⟨f,h⟩ := S.universal _ _ (ok.valid S.G S.g S.valid)
  refine ⟨f,h,?_⟩
  apply S.determine (f.compose f) (Hom.identity S.G)
  intro j hj
  change f.toFun (f.toFun (S.g j)) = S.g j
  rw [h j hj, Hom.on_twist strict hj f h, ok.twice S.G S.g S.valid j hj]

def terminal (D : Data n) : Segment D n Unit where
  G := ⟨(),fun _ _ => (),id,fun _ _ _ => rfl,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ => rfl⟩
  g := fun _ => ()
  valid := ⟨fun i h => (Nat.not_le_of_lt i.isLt h).elim,
    fun _ j h _ => (Nat.not_le_of_lt j.isLt h).elim⟩
  spans := fun _ => ⟨fun _ => false,Subsingleton.elim _ _⟩
  unique := fun _ _ _ i h => (Nat.not_le_of_lt i.isLt h).elim
  universal := fun K _ _ => ⟨⟨fun _ => K.one,rfl,fun _ _ => (K.oneMul _).symm⟩,
    fun i h => (Nat.not_le_of_lt i.isLt h).elim⟩

end UniversalInvolutionGroup.PC
