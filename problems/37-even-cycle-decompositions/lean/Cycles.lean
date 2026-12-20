import Linear

/-!
A graph interpretation of the binary certificate. Edges may be parallel.
Slot injectivity distinguishes all four edges incident with a vertex.
Incidence at exactly two distinct vertices rules out loops.
-/
namespace Quartic.System
noncomputable section
open Classical

variable {V E : Type} (G : System V E)

def Meets (v : V) (e : E) : Prop := ∃ i, G.slot v i = e

structure Graph : Prop where
  injective : ∀ v i j, G.slot v i = G.slot v j → i = j
  other : ∀ v i, ∃ w, w ≠ v ∧
    ∀ u, G.Meets u (G.slot v i) ↔ u = v ∨ u = w
  covers : ∀ e, ∃ v, G.Meets v e

/-- No nonempty proper subset of the selected edges is closed under
adjacency to other selected edges. -/
def Connected (x : Chain E) : Prop :=
  ∀ y, Within y x → y ≠ zero →
    (∀ v i j, y (G.slot v i) = true → x (G.slot v j) = true →
        y (G.slot v j) = true) → y = x

def degree (x : Chain E) (v : V) : Nat :=
  ([x (G.slot v 0), x (G.slot v 1), x (G.slot v 2), x (G.slot v 3)].filter id).length

structure Cycle (x : Chain E) : Prop where
  nonempty : x ≠ zero
  connected : G.Connected x
  simple : ∀ v, G.degree x v = 0 ∨ G.degree x v = 2

inductive CyclePartition (h : Chain E → Bool) : Chain E → Prop where
  | empty : CyclePartition h zero
  | single {x} : G.Cycle x → h x = false → CyclePartition h x
  | join {x y} : apart x y → CyclePartition h x → CyclePartition h y →
      CyclePartition h (plus x y)

private def boundary (x : Chain E) (v : V) : Bool :=
  even4 (x (G.slot v 0)) (x (G.slot v 1)) (x (G.slot v 2)) (x (G.slot v 3))

private def mark {A : Type} (a b : A) : Bool := if b = a then true else false

/-- Linkage away from p, expressed by a chain with the given boundary. -/
private def Link (p : V) (x : Chain E) (a b : V) : Prop :=
  ∃ y, Within y x ∧ (∀ i, y (G.slot p i) = false) ∧
    ∀ v, G.boundary y v = (mark a v ^^ mark b v)

variable {G : System V E}

private theorem addBoundary {x y : Chain E} (v : V) :
    G.boundary (plus x y) v = (G.boundary x v ^^ G.boundary y v) :=
  let h : ∀ a b c d i j k l : Bool,
      even4 (a ^^ i) (b ^^ j) (c ^^ k) (d ^^ l) =
        (even4 a b c d ^^ even4 i j k l) := by decide
  h _ _ _ _ _ _ _ _

private theorem addWithin {x y z : Chain E} (a : Within y x) (b : Within z x) :
    Within (plus y z) x :=
  let h : ∀ u i j : Bool, (i = true → u = true) → (j = true → u = true) →
      (i ^^ j) = true → u = true := by decide
  fun e => h _ _ _ (a e) (b e)

private theorem oneEnd (real : G.Graph) (v : V) (e : E) :
    G.boundary (mark e) v = true ↔ G.Meets v e := by
  by_cases h : G.Meets v e
  · obtain ⟨i,hi⟩ := h
    have eq (j : Fin 4) : mark e (G.slot v j) = decide (j=i) := by
      by_cases hji : j = i
      · subst j
        simp [mark,hi]
      · have no : G.slot v j ≠ e := fun e1 => hji (real.injective v j i (e1.trans hi.symm))
        simp [mark,no,hji]
    have odd : ∀ k : Fin 4, even4 (decide (0=k)) (decide (1=k))
        (decide (2=k)) (decide (3=k)) = true := by decide
    unfold boundary
    rw [eq,eq,eq,eq,odd i]
    exact iff_of_true rfl ⟨i,hi⟩
  · have no (i : Fin 4) : G.slot v i ≠ e := fun hi => h ⟨i,hi⟩
    simp [boundary,mark,no,h,even4]

private theorem oneEdge (real : G.Graph) {a b : V} {e : E} (ne : b ≠ a)
    (ends : ∀ u, G.Meets u e ↔ u = a ∨ u = b) (v : V) :
    G.boundary (mark e) v = (mark a v ^^ mark b v) := by
  apply Bool.eq_iff_iff.mpr
  rw [oneEnd real,ends]
  by_cases ha : v = a
  · subst v
    simp [mark,Ne.symm ne]
  · simp [mark,ha]

private theorem reflexive (p a : V) (x : Chain E) : G.Link p x a a :=
  ⟨zero,fun _ h => (Bool.false_ne_true h).elim,fun _ => rfl,
   fun _ => (Bool.xor_self _).symm⟩

private theorem follow {x : Chain E} {p a b c : V}
    (s : G.Link p x a b) (t : G.Link p x b c) : G.Link p x a c := by
  obtain ⟨y,u,j,v⟩ := s
  obtain ⟨z,w,k,r⟩ := t
  refine ⟨plus y z, addWithin u w, fun i => ?_, fun q => ?_⟩
  · simp [plus,j,k]
  · have cancel : ∀ l m n : Bool, ((l ^^ m) ^^ (m ^^ n)) = (l ^^ n) := by decide
    rw [addBoundary,v,r,cancel]

private theorem unflag {x : Chain E} {e : E} (h : x e = true) :
    Within (mark e) x := by
  intro f hf
  have : f = e := by simpa [mark] using hf
  exact this.symm ▸ h

private theorem step {p v : V} {x : Chain E} {e : E} (g : G.Graph)
    (hv : G.Meets v e) (he : x e = true) (away : ¬ G.Meets p e)
    {w : V} (hw : G.Meets w e) : G.Link p x v w := by
  obtain ⟨i,rfl⟩ := hv
  obtain ⟨u,ne,ends⟩ := g.other v i
  rcases (ends w).mp hw with eq | eq
  · subst w
    exact reflexive _ _ _
  · subst w
    refine ⟨mark (G.slot v i),unflag he,fun k => ?_,oneEdge g ne ends⟩
    have no : G.slot p k ≠ G.slot v i := fun eq => away ⟨k,eq⟩
    simp [mark,no]

/-- If four edges at p were selected, no two of their other ends could
be linked off p. The link with the two edges would be a proper even subset. -/
private theorem noLink {p : V} {x : Chain E} (g : G.Graph) (cir : G.Circuit x)
    (all : ∀ k, x (G.slot p k) = true) {i j : Fin 4} (diff : i ≠ j)
    {u v : V} (one : u ≠ p) (two : v ≠ p)
    (a : ∀ t, G.Meets t (G.slot p i) ↔ t = p ∨ t = u)
    (b : ∀ t, G.Meets t (G.slot p j) ↔ t = p ∨ t = v) :
    ¬ G.Link p x u v := by
  rintro ⟨y,sub,off,defects⟩
  let z := plus y (plus (mark (G.slot p i)) (mark (G.slot p j)))
  have zx : Within z x := addWithin sub (addWithin (unflag (all i)) (unflag (all j)))
  have good : G.Even z := by
    intro t
    have elim : ∀ l m n : Bool,
        ((m ^^ n) ^^ ((l ^^ m) ^^ (l ^^ n))) = false := by decide
    change G.boundary z t = false
    unfold z
    rw [addBoundary,addBoundary,defects,oneEdge g one a,oneEdge g two b,elim]
  have unequal {k l : Fin 4} (h : k ≠ l) :
      G.slot p k ≠ G.slot p l := fun eq => h (g.injective p k l eq)
  have member : z (G.slot p i) = true := by simp [z,plus,off,mark,unequal diff]
  have nz : z ≠ zero := fun eq =>
    Bool.false_ne_true ((congrFun eq (G.slot p i)).symm.trans member)
  have full := cir.2.2 z good zx nz
  have third : ∀ a b : Fin 4, ∃ k : Fin 4, k ≠ a ∧ k ≠ b := by decide
  obtain ⟨k,ki,kj⟩ := third i j
  have unused : z (G.slot p k) = false := by
    simp [z,plus,off,mark,unequal ki,unequal kj]
  rw [full,all] at unused
  exact Bool.false_ne_true unused.symm

/-- Restrict x to the two components reached from slots zero and one,
adjoining those slots at p. This again gives a proper even subset. -/
private theorem noFour {p : V} {x : Chain E} (g : G.Graph)
    (cir : G.Circuit x) (all : ∀ i, x (G.slot p i) = true) : False := by
  let n (i : Fin 4) := Classical.choose (g.other p i)
  have ne (i : Fin 4) : n i ≠ p := (Classical.choose_spec (g.other p i)).1
  have ends (i : Fin 4) : ∀ u, G.Meets u (G.slot p i) ↔ u = p ∨ u = n i :=
    (Classical.choose_spec (g.other p i)).2
  let live (t : V) := G.Link p x (n 0) t ∨ G.Link p x (n 1) t
  let keep (e : E) := ∃ t, t ≠ p ∧ G.Meets t e ∧ live t
  let y : Chain E := fun e => x e && decide (keep e)
  have sub : Within y x := fun _ h => ((Bool.and_eq_true _ _).mp h).1
  have atRoot (i : Fin 4) : y (G.slot p i) = decide (i = 0 ∨ i = 1) := by
    have right : keep (G.slot p i) ↔ live (n i) := by
      constructor
      · rintro ⟨t,notp,inc,hl⟩
        exact ((ends i t).mp inc).resolve_left notp ▸ hl
      · exact fun hl => ⟨n i,ne i,(ends i _).mpr (.inr rfl),hl⟩
    have h : live (n i) ↔ i = 0 ∨ i = 1 := by
      constructor
      · intro ht
        apply Classical.byContradiction
        intro bad
        rcases ht with h0|h1
        · exact noLink g cir all (i:=0) (j:=i) (fun eq => bad (.inl eq.symm))
            (ne 0) (ne i) (ends 0) (ends i) h0
        · exact noLink g cir all (i:=1) (j:=i) (fun eq => bad (.inr eq.symm))
            (ne 1) (ne i) (ends 1) (ends i) h1
      · rintro (rfl|rfl)
        · exact .inl (reflexive _ _ _)
        · exact .inr (reflexive _ _ _)
    simp [y,all,right,h]
  have other (t : V) (notp : t ≠ p) (i : Fin 4) :
      y (G.slot t i) = (x (G.slot t i) && decide (live t)) := by
    by_cases present : x (G.slot t i) = true
    · have eq : keep (G.slot t i) ↔ live t := by
        constructor
        · rintro ⟨w,wn,hw,h⟩
          have move : G.Link p x w t := by
            by_cases hp : G.Meets p (G.slot t i)
            · obtain ⟨j,hj⟩ := hp
              rw [← hj] at hw
              have ht : G.Meets t (G.slot p j) := ⟨i,hj.symm⟩
              have eq : w = t := (((ends j w).mp hw).resolve_left wn).trans
                (((ends j t).mp ht).resolve_left notp).symm
              subst w
              exact reflexive _ _ _
            · exact step g hw present hp ⟨i,rfl⟩
          exact h.elim (fun r => .inl (follow r move)) (fun r => .inr (follow r move))
        · exact fun h => ⟨t,notp,⟨i,rfl⟩,h⟩
      simp [y,eq]
    · simp [y, Bool.eq_false_iff.mpr present]
  have ey : G.Even y := by
    intro t
    by_cases ht : t = p
    · subst t
      rw [atRoot,atRoot,atRoot,atRoot]
      decide
    · rw [other t ht,other t ht,other t ht,other t ht]
      by_cases h : live t
      · simpa [h] using cir.1 t
      · simp [h,even4]
  have yi : y (G.slot p 0) = true := by rw [atRoot]; decide
  have nz : y ≠ zero := fun eq =>
    Bool.false_ne_true ((congrFun eq (G.slot p 0)).symm.trans yi)
  have eq := cir.2.2 y ey sub nz
  have missing : y (G.slot p 2) = false := by rw [atRoot]; decide
  rw [eq,all] at missing
  exact Bool.false_ne_true missing.symm

theorem simple {x : Chain E} (g : G.Graph) (cir : G.Circuit x) : G.Cycle x := by
  refine ⟨cir.2.1,?_,?_⟩
  · intro y sub ne closed
    apply cir.2.2 y _ sub ne
    intro v
    by_cases h : ∃ i, y (G.slot v i) = true
    · obtain ⟨i,yi⟩ := h
      have eq (j : Fin 4) : y (G.slot v j) = x (G.slot v j) :=
        Bool.eq_iff_iff.mpr ⟨sub _, closed v i j yi⟩
      rw [eq,eq,eq,eq]
      exact cir.1 v
    · have none (i : Fin 4) : y (G.slot v i) = false :=
        Bool.eq_false_iff.mpr (fun l => h ⟨i,l⟩)
      simp [none,even4]
  · intro v
    have d : ∀ a b c d : Bool, even4 a b c d = false →
        (a = true ∧ b = true ∧ c = true ∧ d = true) ∨
        ([a,b,c,d].filter id).length = 0 ∨ ([a,b,c,d].filter id).length = 2 := by decide
    rcases d _ _ _ _ (cir.1 v) with h|h|h
    · exfalso
      apply noFour (p:=v) g cir
      intro i
      have fs : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
      rcases fs i with rfl|rfl|rfl|rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2
    · exact .inl h
    · exact .inr h

theorem simplePartition {x : Chain E} {h : Chain E → Bool}
    (g : G.Graph) (p : G.Partition h x) : G.CyclePartition h x := by
  induction p with
  | empty => exact .empty
  | single c s => exact .single (simple g c) s
  | join a _ _ left right => exact .join a left right

theorem simpleDecomposition {sites : List V} {h : Chain E → Bool}
    (g : G.Graph) (u : G.onto sites) (r : G.represented sites h) :
    G.CyclePartition h total :=
  simplePartition g (decomposition u r)

end
end Quartic.System
