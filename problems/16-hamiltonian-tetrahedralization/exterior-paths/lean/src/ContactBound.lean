import Std

/-!
# A necessary condition for an augmented graph with free path ends

A list of core vertices may have arbitrary internal adjacencies. Each
exterior vertex is independent of all other exterior vertices and can
use only its allowed core neighbors. A Hamiltonian path must spend at
least twice the number of exterior vertices minus two core incidences.

Only the order itself, its lack of repetitions and its consecutive
adjacencies are used. The two ends can be anywhere.
-/

namespace ExteriorPath

inductive Node (α β : Type) where
  | core (a : α)
  | ext (b : β)
  deriving DecidableEq, Repr

variable {α β : Type}

def allowed (links : α → β → Bool) : Node α β → Node α β → Prop
  | .core _, .core _ => True
  | .core a, .ext b => links a b = true
  | .ext b, .core a => links a b = true
  | .ext _, .ext _ => False

def Walk {V : Type} (edge : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | a::b::rest => edge a b ∧ Walk edge (b::rest)

def allNodes (T : List α) (E : List β) : List (Node α β) :=
  T.map Node.core ++ E.map Node.ext

/-- A Hamiltonian path uses every vertex once, with arbitrary endpoints. -/
def Hamilton {V : Type} (edge : V → V → Prop) (vertices : List V) : Prop :=
  ∃ order : List V, order.Perm vertices ∧ order.Nodup ∧ Walk edge order

def capacity (links : α → β → Bool) (E : List β) (a : α) : Nat :=
  min 2 (E.filter (links a)).length

def total {V : Type} (f : V → Int) : List V → Int
  | [] => 0
  | x::xs => f x + total f xs

theorem perm_total {V : Type} (f : V → Int) {l r : List V} (h : l.Perm r) :
    total f l = total f r := by
  induction h with
  | nil => rfl
  | cons _ _ step => rw [total,total,step]
  | swap => rw [total,total,total,total,Int.add_left_comm]
  | trans _ _ a b => exact a.trans b

private def mark : Node α β → Int
  | .core _ => 0
  | .ext _ => 1

private def credit (links : α → β → Bool) (E : List β) : Node α β → Int
  | .core a => capacity links E a
  | .ext _ => -2

variable {T : List α} {E : List β} {links : α → β → Bool}

private theorem ext_mem {b : β} (mem : Node.ext b ∈ allNodes T E) : b ∈ E := by
  rcases List.mem_append.mp mem with left | right
  · obtain ⟨a,_,bad⟩ := List.mem_map.mp left
    cases bad
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp right
  cases eq
  exact hy

private theorem one (a : α) (b : β) (mem : b ∈ E) (adj : links a b = true) :
    1 ≤ capacity links E a := by
  have pos := List.length_filter_pos_iff.mpr (show ∃ x ∈ E, links a x = true from ⟨b,mem,adj⟩)
  unfold capacity
  omega

private theorem two (a : α) (b c : β) (mem : b ∈ E) (mem' : c ∈ E)
    (adj : links a b = true) (adj' : links a c = true) (ne : b ≠ c) :
    2 ≤ capacity links E a := by
  have hb : b ∈ E.filter (links a) := List.mem_filter.mpr ⟨mem,adj⟩
  have hc : c ∈ E.filter (links a) := List.mem_filter.mpr ⟨mem',adj'⟩
  unfold capacity
  cases e : E.filter (links a) with
  | nil => rw [e] at hb; cases hb
  | cons x xs =>
    rw [e] at hb hc
    cases xs with
    | nil => exact (ne ((List.mem_singleton.mp hb).trans (List.mem_singleton.mp hc).symm)).elim
    | cons y ys =>
      rw [List.length_cons,List.length_cons]
      omega

/-- The cost at an interior path position bounds the two incidences
with its neighboring exterior vertices. -/
private theorem middle {x y z : Node α β}
    (left : allowed links x y) (right : allowed links y z)
    (mx : x ∈ allNodes T E) (mz : z ∈ allNodes T E) (ne : x ≠ z) :
    mark x + mark z - 2 * mark y ≤ credit links E y := by
  cases y with
  | ext b =>
    cases x <;> cases z <;> simp only [allowed,mark,credit] at left right ⊢ <;> trivial
  | core a =>
    cases x with
    | core _ =>
      cases z with
      | core _ => simp [credit,mark]
      | ext c =>
        have := one a c (ext_mem mz) right
        simp only [credit,mark]; omega
    | ext b =>
      cases z with
      | core _ =>
        have := one a b (ext_mem mx) left
        simp only [credit,mark]; omega
      | ext c =>
        have := two a b c (ext_mem mx) (ext_mem mz) left right
          (fun e => ne (congrArg Node.ext e))
        simp only [credit,mark]; omega

private theorem endpoint {x y : Node α β} (E : List β) (edge : allowed links x y) :
    mark y - mark x - 1 ≤ credit links E x := by
  cases x <;> cases y <;> simp only [allowed,mark,credit] at edge ⊢ <;> first | contradiction | omega

private theorem reverse {x y : Node α β} (edge : allowed links x y) : allowed links y x := by
  cases x <;> cases y <;> exact edge

/-- The difference of the two exterior indicators telescopes. -/
private theorem tail_bound (T : List α) (E : List β) (links : α → β → Bool)
    (r : List (Node α β)) (a b : Node α β)
    (sub : ∀ v ∈ a::b::r, v ∈ allNodes T E)
    (different : (a::b::r).Nodup) (walk : Walk (allowed links) (a::b::r)) :
    mark a - mark b - 1 ≤ total (credit links E) (b::r) := by
  induction r generalizing a b with
  | nil =>
    rw [total,total,Int.add_zero]
    exact endpoint E (reverse walk.1)
  | cons c r ih =>
    obtain ⟨ab,tail⟩ := walk
    obtain ⟨no,nd⟩ := List.nodup_cons.mp different
    have ac : a ≠ c := fun eq => no (by simp [eq])
    have localBound := middle ab tail.1 (sub _ (.head _))
      (sub _ (.tail _ (.tail _ (.head _)))) ac
    have rest := ih b c (fun v hv => sub _ (.tail _ hv)) nd tail
    rw [total]
    omega

theorem walk_mono {V : Type} {edge weak : V → V → Prop} {xs : List V}
    (imp : ∀ x y, edge x y → weak x y) (walk : Walk edge xs) : Walk weak xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b r => exact ⟨imp _ _ walk.1,ih walk.2⟩

private theorem weight (T : List α) (E : List β) (links : α → β → Bool) :
    total (credit links E) (allNodes T E) =
      total (fun a => (capacity links E a : Int)) T - 2*(E.length : Int) := by
  induction T with
  | nil =>
    change total (credit links E) (E.map Node.ext) = 0 - 2*(E.length : Int)
    suffices ∀ z : List β, total (credit links E) (z.map Node.ext) = 0 - 2*(z.length : Int)
      from this E
    intro z
    induction z with
    | nil => rfl
    | cons b bs ih =>
      rw [List.map_cons,total,List.length_cons]
      simp only [credit]
      omega
  | cons a T ih =>
    change total (credit links E) (.core a :: allNodes T E) = _
    rw [total,total,ih]
    simp only [credit]
    omega

/-- Fewer than 2m−2 distinct exterior incidences rule out a Hamiltonian
path even if the core graph is completed to a clique. -/
theorem needed {edge : Node α β → Node α β → Prop}
    (weak : ∀ x y, edge x y → allowed links x y)
    (path : Hamilton edge (allNodes T E)) :
    2*(E.length : Int) - 2 ≤ total (fun a => (capacity links E a : Int)) T := by
  obtain ⟨xs,perm,nd,chain⟩ := path
  have bound : -2 ≤ total (credit links E) xs := by
    cases xs with
    | nil => rw [total]; decide
    | cons a xs =>
      cases xs with
      | nil =>
        cases a <;> simp only [total,credit] <;> omega
      | cons b r =>
        have all := walk_mono weak chain
        have tail := tail_bound T E links r a b (fun _ h => perm.mem_iff.mp h) nd all
        have head := endpoint E all.1
        rw [total]
        omega
  rw [perm_total _ perm,weight] at bound
  omega

#print axioms needed
end ExteriorPath
