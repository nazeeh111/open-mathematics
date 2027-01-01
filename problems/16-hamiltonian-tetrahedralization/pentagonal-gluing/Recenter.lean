import Std

/-!
# Changing the center along the dissection path

The vertices of the red polygon are numbered from zero. In the
nontrivial tree case start at the first internal mark of one leaf.
Number the nodes of the dissection path from that leaf to the other.

The input gives the incidences of the two rings and of a path.
At each red corner, the incident nodes walk from the preceding
side owner to the following one across cuts ending at that corner.
No separation of the two leaves by a given cut is assumed.
The proof finds the unmarked gap, proves it meets every cut and
constructs an injective labeling of the residual graph by integers
with each edge joining consecutive labels.

The geometric ring lemmas and the identification of the dissection
tree as a singleton or a path are arguments in the paper.
-/

namespace Recenter

variable {V : Type}

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u

namespace Graph

variable (G : Graph V)

def near (p v : V) : Prop :=
  p = v ∨ G.adj p v ∨ ∃ x, G.adj p x ∧ G.adj x v

def red (p v : V) : Prop := p ≠ v ∧ ¬ G.adj p v ∧ G.near p v

def far (p v : V) : Prop := ¬ G.near p v

/-- The induced graph off the two-neighborhood embeds in a path. -/
def paths (p : V) : Prop :=
  ∃ f : V → Nat,
    (∀ u v, G.far p u → G.far p v → f u = f v → u = v) ∧
    (∀ u v, G.far p u → G.far p v → G.adj u v →
      f u + 1 = f v ∨ f v + 1 = f u)

/-- Every nonempty induced subgraph of the residual graph has a
vertex with at most one neighbor there. -/
def forest (p : V) : Prop :=
  ∀ S : V → Prop, (∃ u, S u) → (∀ u, S u → G.far p u) →
    ∃ u, S u ∧ ∀ v w, S v → S w → G.adj u v → G.adj u w → v = w

theorem acyclic {p : V} (h : G.paths p) : G.forest p := by
  obtain ⟨f,inj,edge⟩ := h
  rintro S ⟨x,hx⟩ sub
  have least (n : Nat) (hn : ∃ y, S y ∧ f y = n) :
      ∃ y, S y ∧ ∀ z, S z → f y ≤ f z := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases better : ∃ z, S z ∧ f z < n
      · obtain ⟨z,hz,lt⟩ := better
        exact ih (f z) lt ⟨z,hz,rfl⟩
      · obtain ⟨y,hy,he⟩ := hn
        refine ⟨y,hy,?_⟩
        intro z hz
        rw [he]
        exact Nat.le_of_not_lt (fun lt => better ⟨z,hz,lt⟩)
  obtain ⟨u,hu,lo⟩ := least (f x) ⟨x,hx,rfl⟩
  refine ⟨u,hu,?_⟩
  intro v w hv hw ev ew
  apply inj v w (sub v hv) (sub w hw)
  have a := edge u v (sub u hu) (sub v hv) ev
  have b := edge u w (sub u hu) (sub w hw) ew
  have c := lo v hv
  have d := lo w hw
  omega

end Graph

def consecutive (n i j : Nat) : Prop :=
  i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)

/-- Side i runs from vertex i to vertex i+1. At the last side the
second endpoint repeats vertex zero. -/
structure Ring (G : Graph V) (p : V) where
  n : Nat
  pos : 0 < n
  point : Nat → V
  last : point n = point 0
  second : ∀ v, G.red p v → ∃ i, i < n ∧ point i = v
  green : Nat → V
  triangle : ∀ i, i < n → G.adj p (green i) ∧
    G.adj (green i) (point i) ∧ G.adj (green i) (point (i+1))
  marks : List Nat
  count : marks.length = 5
  change : ∀ i, i+1 < n → green i ≠ green (i+1) → i+1 ∈ marks

/-- Each edge of the dissection path has two red ends. For a blue
edge these are the opposite vertices of its incident triangles. -/
def atEnd (ends : Nat → Nat × Nat) (e i : Nat) : Prop :=
  (ends e).1 = i ∨ (ends e).2 = i

inductive Fan (ends : Nat → Nat × Nat) (i : Nat) (a : Nat) : Nat → Prop
  | start : Fan ends i a a
  | up {b} : Fan ends i a b → atEnd ends b i → Fan ends i a (b+1)
  | down {b} : Fan ends i a (b+1) → atEnd ends b i → Fan ends i a b

variable {G : Graph V} {p : V}

/-- A path with nodes 0 through d. A side is owned by its incident
node. Each blue site is a node. Every chord occurs among the cuts. -/
structure Dissection (R : Ring G p) where
  d : Nat
  owner : Nat → Nat
  ownerBound : ∀ i, i < R.n → owner i ≤ d
  node : V → Nat
  nodeBound : ∀ v, G.far p v → node v ≤ d
  side : ∀ i, i < R.n → ∀ v, G.far p v → node v = owner i → G.adj (R.point i) v
  ends : Nat → Nat × Nat
  around : ∀ i, i+1 < R.n → Fan ends (i+1) (owner i) (owner (i+1))
  touches : ∀ e, e < d → ∀ v, G.far p v → (node v = e ∨ node v = e+1) →
    G.adj (R.point (ends e).1) v ∧ G.adj (R.point (ends e).2) v
  chord : ∀ i j, i < R.n → j < R.n → G.adj (R.point i) (R.point j) →
    ¬ consecutive R.n i j → ∃ e, e < d ∧ (ends e = (i,j) ∨ ends e = (j,i))

variable {R : Ring G p}

/-- In the nonsingleton case 0 and a are the extreme internal marks
at the first leaf, b and c at the other. Only four incident sides
will be used. -/
def leafRuns (T : Dissection R) : Prop :=
  T.d = 0 ∨ ∃ a b c, 0 < a ∧ a < b ∧ b < c ∧ c < R.n ∧
    0 ∈ R.marks ∧ a ∈ R.marks ∧ b ∈ R.marks ∧ c ∈ R.marks ∧
    T.owner a = 0 ∧ T.owner (b-1) = T.d ∧
    T.owner c = T.d ∧ T.owner (R.n-1) = 0

def spans (T : Dissection R) (a b : Nat) : Prop :=
  (T.owner a = 0 ∧ T.owner (b-1) = T.d) ∨
  (T.owner a = T.d ∧ T.owner (b-1) = 0)

def gap (R : Ring G p) (a b : Nat) : Prop :=
  ∀ i, a < i → i < b → i ∉ R.marks

private theorem bound {xs ys : List Nat} (nd : xs.Nodup) (h : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp nd
    have mem : x ∈ ys := h List.mem_cons_self
    have smaller : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := by
        intro eq
        exact hx (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (h (List.mem_cons_of_mem x hy))
    have step := ih hd smaller
    rw [List.length_erase_of_mem mem] at step
    have pos := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

def leafMarks (ls : List (Nat × Nat)) : List Nat :=
  ls.flatMap fun x => [x.1,x.2]

/-- Each leaf has been assigned two of its internal marks. -/
theorem atMostTwo (R : Ring G p) (ls : List (Nat × Nat))
    (distinct : (leafMarks ls).Nodup) (used : leafMarks ls ⊆ R.marks) :
    ls.length ≤ 2 := by
  have length : (leafMarks ls).length = 2 * ls.length := by
    clear distinct used
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      change (x.1 :: x.2 :: leafMarks xs).length = _
      rw [List.length_cons,List.length_cons,List.length_cons,ih]
      omega
  have le := bound distinct used
  rw [R.count,length] at le
  omega

theorem chooseGap (T : Dissection R) (h : leafRuns T) :
    ∃ a b, a < b ∧ b ≤ R.n ∧ gap R a b ∧ spans T a b := by
  rcases h with h | ⟨a,b,c,ha,hb,hc,hn,m₀,ma,mb,mc,la,lb,lc,ld⟩
  · have hzero : T.owner 0 = 0 := Nat.eq_zero_of_le_zero (h ▸ T.ownerBound 0 R.pos)
    exact ⟨0,1,by decide,R.pos,fun _ h₁ h₂ => by omega,
      Or.inl ⟨hzero,hzero.trans h.symm⟩⟩
  by_cases extra : ∃ i, a < i ∧ i < b ∧ i ∈ R.marks
  · obtain ⟨i,hi,hi',mi⟩ := extra
    refine ⟨c,R.n,hn,Nat.le_refl _,?_,Or.inr ⟨lc,ld⟩⟩
    intro j hj hj' mj
    have nd : [0,a,i,b,c,j].Nodup := by
      simp [List.nodup_cons] <;> omega
    have incl : [0,a,i,b,c,j] ⊆ R.marks := by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have no := bound nd incl
    rw [R.count] at no
    change 6 ≤ 5 at no
    omega
  · exact ⟨a,b,hb,by omega,fun i x y z => extra ⟨i,x,y,z⟩,Or.inl ⟨la,lb⟩⟩

private theorem along {P : Nat → Prop} {a b : Nat} (h : P a) (ab : a ≤ b)
    (next : ∀ i, a ≤ i → i < b → P i → P (i+1)) : P b := by
  induction b with
  | zero => have e : a = 0 := by omega
            exact e ▸ h
  | succ b ih =>
    by_cases eq : a = b+1
    · exact eq ▸ h
    · have ht : a ≤ b := by omega
      exact next b ht (Nat.lt_succ_self _) (ih ht (fun i hi hj => next i hi (by omega)))

theorem greenArc {a b : Nat} (ab : a < b) (hn : b ≤ R.n) (clear : gap R a b) :
    G.adj p (R.green a) ∧
    ∀ i, a ≤ i → i ≤ b → G.adj (R.green a) (R.point i) := by
  refine ⟨(R.triangle a (by omega)).1,?_⟩
  intro i hi hi'
  by_cases e : i = a
  · subst i
    exact (R.triangle a (by omega)).2.1
  have stable : R.green a = R.green (i-1) := by
    apply along (P := fun j => R.green a = R.green j) (a := a) rfl (by omega)
    intro k h₁ h₂ h₃
    apply h₃.trans
    exact Classical.byContradiction fun different =>
      clear (k+1) (by omega) (by omega) (R.change k (by omega) different)
  rw [stable]
  have side := (R.triangle (i-1) (by omega)).2.2
  rwa [show i-1+1=i by omega] at side

theorem fanSide {cuts : Nat → Nat × Nat} {i a b e : Nat}
    (h : Fan cuts i a b) (absent : ¬ atEnd cuts e i) : a ≤ e ↔ b ≤ e := by
  induction h with
  | start => rfl
  | @up k _ he ih =>
    have ne : k ≠ e := fun eq => absent (eq ▸ he)
    omega
  | @down k _ he ih =>
    have ne : k ≠ e := fun eq => absent (eq ▸ he)
    omega

/-- A cut missed at every intermediate corner cannot separate the
owners of the extreme sides. -/
theorem meet (T : Dissection R) {a b : Nat} (ab : a < b) (hn : b ≤ R.n)
    (h : spans T a b) {e : Nat} (he : e < T.d) :
    ∃ i, a < i ∧ i < b ∧ atEnd T.ends e i := by
  apply Classical.byContradiction
  intro miss
  have eq : T.owner a ≤ e ↔ T.owner (b-1) ≤ e := by
    apply along (P := fun j => T.owner a ≤ e ↔ T.owner j ≤ e) (a := a) Iff.rfl (by omega)
    intro i h₁ h₂ h₃
    exact h₃.trans (fanSide (T.around i (by omega))
      (fun hi => miss ⟨i+1,by omega,by omega,hi⟩))
  unfold spans at h
  omega

/-- Put the break immediately before a vertex already reached. -/
def rank (n k i : Nat) : Nat := if i < k then n+i else i

theorem cutCycle {n k i j : Nat} (hi : i < n) (hj : j < n)
    (hk : k < n) (ni : i ≠ k) (nj : j ≠ k) (edge : consecutive n i j) :
    rank n k i + 1 = rank n k j ∨ rank n k j + 1 = rank n k i := by
  unfold consecutive at edge
  unfold rank
  split <;> split <;> omega

theorem label {g : V} {a : Nat} (ha : a < R.n) (first : G.adj g (R.point a))
    (red : ∀ v, G.far g v → G.red p v)
    (only : ∀ i j, i < R.n → j < R.n → G.far g (R.point i) →
      G.far g (R.point j) → G.adj (R.point i) (R.point j) → consecutive R.n i j) :
    G.paths g := by
  have index (v : V) : ∃ i, G.far g v →
      i < R.n ∧ R.point i = v ∧ i ≠ a := by
    by_cases h : G.far g v
    · obtain ⟨i,hi,eq⟩ := R.second v (red v h)
      refine ⟨i,fun _ => ⟨hi,eq,?_⟩⟩
      intro hit
      rw [hit] at eq
      exact h (Or.inr (Or.inl (eq ▸ first)))
    · exact ⟨0,fun e => (h e).elim⟩
  let key (v : V) := Classical.choose (index v)
  have good (v : V) (h : G.far g v) :
      key v < R.n ∧ R.point (key v) = v ∧ key v ≠ a :=
    Classical.choose_spec (index v) h
  refine ⟨fun v => rank R.n a (key v),?_,?_⟩
  · intro u v hu hv eq
    obtain ⟨iu,eu,_⟩ := good u hu
    obtain ⟨iv,ev,_⟩ := good v hv
    have same : key u = key v := by
      change rank R.n a (key u) = rank R.n a (key v) at eq
      unfold rank at eq
      split at eq <;> split at eq <;> omega
    exact eu.symm.trans ((congrArg R.point same).trans ev)
  · intro u v hu hv edge
    obtain ⟨iu,eu,nu⟩ := good u hu
    obtain ⟨iv,ev,nv⟩ := good v hv
    apply cutCycle iu iv ha nu nv
    exact only _ _ iu iv (eu.symm ▸ hu) (ev.symm ▸ hv) (by rw [eu,ev]; exact edge)

theorem moveCenter (T : Dissection R) (leaves : leafRuns T) :
    ∃ g, G.adj p g ∧ G.paths g := by
  obtain ⟨a,b,ab,hn,clear,both⟩ := chooseGap T leaves
  obtain ⟨neighbor,arc⟩ := greenArc ab hn clear
  let g := R.green a
  have ha : a < R.n := by omega
  have first : G.adj g (R.point a) := arc a (Nat.le_refl _) (Nat.le_of_lt ab)
  have endpoint (e : Nat) (he : e < T.d) :
      G.adj g (R.point (T.ends e).1) ∨ G.adj g (R.point (T.ends e).2) := by
    obtain ⟨i,h₁,h₂,h₃⟩ := meet T ab hn both he
    have atI := arc i (Nat.le_of_lt h₁) (Nat.le_of_lt h₂)
    rcases h₃ with eq | eq
    · exact Or.inl (eq.symm ▸ atI)
    · exact Or.inr (eq.symm ▸ atI)
  have blue (v : V) (h : G.far p v) : G.near g v := by
    have nv := T.nodeBound v h
    by_cases singleton : T.d = 0
    · have own := T.ownerBound a ha
      exact Or.inr (Or.inr ⟨R.point a,first,T.side a ha v h (by omega)⟩)
    · have edge : ∃ e, e < T.d ∧ (T.node v = e ∨ T.node v = e+1) := by
        by_cases z : T.node v = 0
        · exact ⟨0,by omega,Or.inl z⟩
        · exact ⟨T.node v - 1,by omega,Or.inr (by omega)⟩
      obtain ⟨e,he,atBlue⟩ := edge
      obtain ⟨l,r⟩ := T.touches e he v h atBlue
      rcases endpoint e he with eq | eq
      · exact Or.inr (Or.inr ⟨_,eq,l⟩)
      · exact Or.inr (Or.inr ⟨_,eq,r⟩)
  refine ⟨g,neighbor,label ha first ?_ ?_⟩
  · intro v h
    have back : G.adj g p := G.symm neighbor
    refine ⟨fun eq => h (Or.inr (Or.inl (eq ▸ back))),
      fun hv => h (Or.inr (Or.inr ⟨p,back,hv⟩)),?_⟩
    exact Classical.byContradiction fun hv => h (blue v hv)
  · intro i j hi hj u v adj
    apply Classical.byContradiction
    intro notSide
    obtain ⟨e,he,xy⟩ := T.chord i j hi hj adj notSide
    have missI : ¬ G.adj g (R.point i) := fun h => u (Or.inr (Or.inl h))
    have missJ : ¬ G.adj g (R.point j) := fun h => v (Or.inr (Or.inl h))
    have contact := endpoint e he
    rcases xy with eq | eq <;> rw [eq] at contact
    · exact contact.elim missI missJ
    · exact contact.elim missJ missI

/-- A selected center may be moved off any independent selected set. -/
theorem unselected (T : Dissection R) (leaves : leafRuns T)
    (S : V → Prop) (hp : S p)
    (independent : ∀ u v, S u → S v → ¬ G.adj u v) :
    ∃ g, G.adj p g ∧ ¬ S g ∧ G.paths g ∧ G.forest g := by
  obtain ⟨g,edge,h⟩ := moveCenter T leaves
  exact ⟨g,edge,fun hg => independent p g hp hg edge,h,G.acyclic h⟩

end Recenter

#print axioms Recenter.Graph.acyclic
#print axioms Recenter.atMostTwo
#print axioms Recenter.chooseGap
#print axioms Recenter.greenArc
#print axioms Recenter.fanSide
#print axioms Recenter.meet
#print axioms Recenter.cutCycle
#print axioms Recenter.label
#print axioms Recenter.moveCenter
#print axioms Recenter.unselected
