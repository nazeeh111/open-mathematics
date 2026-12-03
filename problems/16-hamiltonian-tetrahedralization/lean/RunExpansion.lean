import Std

/-! Expanding a compressed Hamiltonian path. Each representative becomes an
oriented nonempty chain; an unchanged branch is a one-cell chain. -/
namespace RunExpansion

inductive Walk {V : Type} (edge : V → V → Prop) : V → List V → V → Prop where
  | one (a : V) : Walk edge a [a] a
  | step {a b c : V} {tail : List V} :
      edge a b → Walk edge b tail c → Walk edge a (a :: tail) c

structure SpanningPath {V : Type} (edge : V → V → Prop)
    (a : V) (nodes : List V) (b : V) : Prop where
  walk : Walk edge a nodes b
  simple : nodes.Nodup
  covers : ∀ v, v ∈ nodes

private theorem joinWalk {W : Type} {E : W → W → Prop} {a b c d : W}
    {xs ys : List W} (x : Walk E a xs b) (seam : E b c) (y : Walk E c ys d) :
    Walk E a (xs ++ ys) d := by
  induction x with
  | one => exact .step seam y
  | step h _ ih => exact .step h (ih seam)

private theorem substitute {V W : Type} {E : V → V → Prop} {R : W → W → Prop}
    {a b : V} {xs : List V} (w : Walk E a xs b)
    (block : V → List W) (first last : V → W)
    (internal : ∀ v, Walk R (first v) (block v) (last v))
    (contact : ∀ u v, E u v → R (last u) (first v)) :
    Walk R (first a) (xs.flatMap block) (last b) := by
  induction w with
  | one a => simpa using internal a
  | step h _ ih => exact joinWalk (internal _) (contact _ _ h) ih

/-- A positive-length indexed chain realizes its full listing by consecutive steps. -/
private theorem chainWalk {W : Type} {R : W → W → Prop} (n : Nat)
    (f : Fin (n+1) → W) (h : ∀ i : Fin n, R (f i.castSucc) (f i.succ)) :
    Walk R (f 0) (List.ofFn f) (f (Fin.last n)) := by
  induction n with
  | zero => simpa [List.ofFn_succ] using Walk.one (edge := R) (f 0)
  | succ n ih =>
    rw [List.ofFn_succ]
    exact .step (h 0) (ih (fun j => f j.succ) (fun i => h i.succ))

/-- The fiber of each old node is its full run, indexed from its chosen entry
toward its exit. An end run may freely orient its unused extremity. -/
abbrev Cell {V : Type} (lengthMinusOne : V → Nat) :=
  Sigma fun v => Fin (lengthMinusOne v + 1)

def run {V : Type} (k : V → Nat) (v : V) : List (Cell k) :=
  List.ofFn (fun i => ⟨v,i⟩)

/-- E may consist solely of the directed steps actually used in the compressed
order. The result accepts any ambient expanded graph containing the consecutive
run edges and the contacts used by that order. No contact precedes the first
node or follows the last node. -/
theorem expand_path {V : Type} {E : V → V → Prop} {start finish : V}
    {order : List V} (old : SpanningPath E start order finish) (k : V → Nat)
    (R : Cell k → Cell k → Prop)
    (within : ∀ v (i : Fin (k v)), R ⟨v,i.castSucc⟩ ⟨v,i.succ⟩)
    (between : ∀ u v, E u v → R ⟨u,Fin.last (k u)⟩ ⟨v,0⟩) :
    SpanningPath R ⟨start,0⟩ (order.flatMap (run k)) ⟨finish,Fin.last (k finish)⟩ := by
  constructor
  · apply substitute old.walk (run k) (fun v => ⟨v,0⟩) (fun v => ⟨v,Fin.last (k v)⟩)
    · intro v
      exact chainWalk (R := R) (k v) (fun i => ⟨v,i⟩) (within v)
    · exact between
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro v _
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij heq
      simp only [run, List.getElem_ofFn] at heq
      cases heq
      omega
    · apply old.simple.imp
      intro u v huv x hx y hy hxy
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
      exact huv (congrArg Sigma.fst hxy)
  · rintro ⟨v,i⟩
    exact List.mem_flatMap.mpr ⟨v,old.covers v,List.mem_ofFn.mpr ⟨i,rfl⟩⟩

end RunExpansion

#print axioms RunExpansion.expand_path
