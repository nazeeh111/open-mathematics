import Std

namespace ConeFlipRound

/-- The outside includes any other disjoint flip patches. After a forward
flip the tetrahedron without the old apex is the center; the other two
new tetrahedra retain the external contacts. -/
inductive Forward (V : Type)
  | center | left | right | outside (v : V)

def forwardEdge {V} (outsideEdges : Forward V → Forward V → Prop) :
    Forward V → Forward V → Prop
  | .center, .left | .center, .right | .left, .center | .right, .center => True
  | .center, _ | _, .center => False
  | .left, .right | .right, .left => True
  | a,b => outsideEdges a b

/-- Only the mate has a face adjacency to the ear produced by a reverse flip. -/
inductive Reverse (V : Type)
  | ear | mate | outside (v : V)

def reverseEdge {V} (outsideEdges : Reverse V → Reverse V → Prop) :
    Reverse V → Reverse V → Prop
  | .ear, .mate | .mate, .ear => True
  | .ear, _ | _, .ear => False
  | a,b => outsideEdges a b

def Simple {V} {n : Nat} (p : Fin n → V) := ∀ i j, p i = p j → i=j
def Follows {V} {n : Nat} (p : Fin n → V) (edge : V → V → Prop) :=
  ∀ i j : Fin n, i.val+1=j.val → edge (p i) (p j)

private theorem before_center {V} {n : Nat} {p : Fin n → Forward V}
    {g : Forward V → Forward V → Prop} (simple : Simple p) (walk : Follows p (forwardEdge g))
    {c l r : Fin n} (hc : p c = .center) (hl : p l = .left) (hr : p r = .right)
    (before : 0 < c.val) : c.val-1 = l.val ∨ c.val-1 = r.val := by
  let pred : Fin n := ⟨c.val-1, by have := c.isLt; omega⟩
  have h := walk pred c (by dsimp [pred]; omega)
  rw [hc] at h
  cases e : p pred with
  | left => exact Or.inl (congrArg Fin.val (simple pred l (e.trans hl.symm)))
  | right => exact Or.inr (congrArg Fin.val (simple pred r (e.trans hr.symm)))
  | center | outside => simp [e,forwardEdge] at h

private theorem after_center {V} {n : Nat} {p : Fin n → Forward V}
    {g : Forward V → Forward V → Prop} (simple : Simple p) (walk : Follows p (forwardEdge g))
    {c l r : Fin n} (hc : p c = .center) (hl : p l = .left) (hr : p r = .right)
    (after : c.val+1 < n) : c.val+1 = l.val ∨ c.val+1 = r.val := by
  let succ : Fin n := ⟨c.val+1,after⟩
  have h := walk c succ rfl
  rw [hc] at h
  cases e : p succ with
  | left => exact Or.inl (congrArg Fin.val (simple succ l (e.trans hl.symm)))
  | right => exact Or.inr (congrArg Fin.val (simple succ r (e.trans hr.symm)))
  | center | outside => simp [e,forwardEdge] at h

/-- If the exitless cell is not at a global endpoint, all three cells of
its clique are consecutive and the contact owners lie on opposite sides. -/
theorem interior_center {V} {n : Nat} {p : Fin n → Forward V}
    {g : Forward V → Forward V → Prop} (simple : Simple p) (walk : Follows p (forwardEdge g))
    {c l r : Fin n} (hc : p c = .center) (hl : p l = .left) (hr : p r = .right)
    (before : 0 < c.val) (after : c.val+1 < n) :
    (l.val+1=c.val ∧ c.val+1=r.val) ∨ (r.val+1=c.val ∧ c.val+1=l.val) := by
  have hb := before_center simple walk hc hl hr before
  have ha := after_center simple walk hc hl hr after
  omega

def inTriple (c l r i : Nat) := i=c ∨ i=l ∨ i=r

/-- A maximal nonempty interval of cluster positions, avoiding both global
endpoints. Its immediate predecessor and successor are outside the cluster. -/
def InternalVisit (n : Nat) (inside : Nat → Prop) (a b : Nat) :=
  0<a ∧ a≤b ∧ b+1<n ∧ (∀ i, a≤i → i≤b → inside i) ∧ ¬inside (a-1) ∧ ¬inside (b+1)

private theorem visit_bound (n c l r : Nat) (hc : c<n)
    (prev : 0<c → c-1=l ∨ c-1=r) (next : c+1<n → c+1=l ∨ c+1=r)
    {i j k h : Nat} (v : InternalVisit n (inTriple c l r) i j)
    (w : InternalVisit n (inTriple c l r) k h) (order : j<k) : False := by
  obtain ⟨vi,vij,vj,v,vl,vr⟩ := v
  obtain ⟨wk,wkh,wh,w,wl,wr⟩ := w
  have a := v i (Nat.le_refl _) vij
  have b := v j vij (Nat.le_refl _)
  have d := w k (Nat.le_refl _) wkh
  have e := w h wkh (Nat.le_refl _)
  unfold inTriple at a b d e vl vr wl wr
  omega

/-- No two distinct internal visits to this cluster occur in a simple
spanning path. The three Fin indices are supplied by coverage. -/
theorem no_two_internal {V} {n : Nat} {p : Fin n → Forward V}
    {g : Forward V → Forward V → Prop} (simple : Simple p) (walk : Follows p (forwardEdge g))
    {c l r : Fin n} (hc : p c = .center) (hl : p l = .left) (hr : p r = .right)
    {i j k h : Nat} (v : InternalVisit n (inTriple c.val l.val r.val) i j)
    (w : InternalVisit n (inTriple c.val l.val r.val) k h) : ¬ j<k :=
  visit_bound n c.val l.val r.val c.isLt (before_center simple walk hc hl hr)
    (after_center simple walk hc hl hr) v w

theorem reverse_ear_endpoint {V} {n : Nat} {p : Fin n → Reverse V}
    {g : Reverse V → Reverse V → Prop} (simple : Simple p) (walk : Follows p (reverseEdge g))
    {i : Fin n} (ear : p i = .ear) : i.val=0 ∨ i.val+1=n := by
  apply Classical.byContradiction
  intro h
  have hi := i.isLt
  let a : Fin n := ⟨i.val-1,by omega⟩
  let b : Fin n := ⟨i.val+1,by omega⟩
  have prev := walk a i (by dsimp [a]; omega)
  have next := walk i b rfl
  rw [ear] at prev next
  have pa : p a = .mate := by cases v : p a <;> simp_all [reverseEdge]
  have pb : p b = .mate := by cases v : p b <;> simp_all [reverseEdge]
  have eq := congrArg Fin.val (simple a b (pa.trans pb.symm))
  dsimp [a,b] at eq
  omega

#print axioms interior_center
#print axioms no_two_internal
#print axioms reverse_ear_endpoint
end ConeFlipRound
