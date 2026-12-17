import Unicyclic

/-! Remove the initial choice of a split, the naming of the layers and
the two initial bits from the closed-walk result. -/
namespace Branches

def rename (h : Bool) (c x : Q) : Q :=
  mk (read x h ^^ low c) (read x (!h) ^^ high c)

def back (h : Bool) (c p : Q) : Q :=
  let z := mk (low p ^^ low c) (high p ^^ high c)
  mk (read z h) (read z (!h))

def state (h : Bool) (c i : Q) : Q :=
  mk (low i ^^ h) (high i ^^ read c (low i))

def tips (h : Bool) (c : Q) (t : Pair) : Pair :=
  (.tip (rename h c (value t.1)), .tip (rename h c (value t.2)))

private theorem undo : ∀ (h : Bool) (c p : Q) (b : Bool),
    read (back h c p) (b ^^ h) = (read p b ^^ read c b) := by decide +kernel

private theorem named : ∀ (h : Bool) (c x : Q) (b : Bool),
    read (rename h c x) b = (read x (b ^^ h) ^^ read c b) := by decide +kernel

private theorem edge : ∀ (h : Bool) (c i : Q),
    low (state h c i) = (low i ^^ h) ∧
    high (state h c i) = (high i ^^ read c (low i)) := by decide +kernel

theorem lift (h : Bool) (c : Q) (t : Pair) (i j : Q)
    (s : Realized (tips h c t) i j) :
    Realized t (state h c i) (state h c j) := by
  obtain ⟨k,l,p,e,incoming,outgoing,left,right⟩ := s
  change read (rename h c (value t.1)) k = read p k at left
  change read (rename h c (value t.2)) l = read p l at right
  rw [named] at left right
  refine ⟨k ^^ h,l ^^ h,back h c p,?_,?_,?_,?_,?_⟩
  · rw [(edge h c i).1,(edge h c j).1]
    exact (show ∀ a b c d u : Bool, (a ^^ b ^^ c ^^ d) = false →
      ((a ^^ u) ^^ (b ^^ u) ^^ (c ^^ u) ^^ (d ^^ u)) = false by decide) _ _ _ _ _ e
  · rw [(edge h c i).1,(edge h c i).2,undo,incoming]
  · rw [(edge h c j).1,(edge h c j).2,undo,← outgoing]
    exact (show ∀ a b : Bool, ((a ^^ b) ^^ true) = ((a ^^ true) ^^ b) by decide) _ _
  · rw [undo,← left,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    exact (tree _).2 _
  · rw [undo,← right,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    exact (tree _).2 _

private theorem liftAll (h : Bool) (c : Q) (ts : List Pair) (i j : Q)
    (s : Span (ts.map (tips h c)) i j) :
    Span ts (state h c i) (state h c j) := by
  induction ts generalizing i with
  | nil =>
    change i = j at s
    subst i
    rfl
  | cons t ts ih =>
    rw [List.map_cons,Span] at s
    obtain ⟨a,l,r⟩ := s
    exact ⟨_,lift h c t i a l,ih a r⟩

private theorem same (h : Bool) (c : Q) (ts : List Pair) :
    odd (ts.map (tips h c)) = odd ts ∧ spl (ts.map (tips h c)) = spl ts := by
  have m : ∀ a b : Q, ∀ (d : Bool) (w : Q),
      (parity (rename d w a) ^^ parity (rename d w b)) = (parity a ^^ parity b) := by
    decide +kernel
  induction ts with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    rw [List.map_cons,odd,odd,spl,spl,ih.1,ih.2]
    have g : Split (tips h c t) = Split t := by
      rw [Split,Split,← (tree t.1).1,← (tree t.2).1]
      exact m _ _ _ _
    rw [g]
    exact ⟨rfl,rfl⟩

theorem firstSplit (t : Pair) (ts : List Pair) (f : Split t = true)
    (len : odd (t :: ts) = true) (par : spl (t :: ts) = false) :
    ∃ i, Span (t :: ts) i i := by
  have choice : ∀ a b : Q, (parity a ^^ parity b) = true →
      ∃ (h : Bool) (c : Q), rename h c a = 0 ∧ rename h c b = 2 := by
    decide +kernel
  rw [Split,← (tree t.1).1,← (tree t.2).1] at f
  obtain ⟨h,c,a,b⟩ := choice _ _ f
  have s := same h c (t :: ts)
  rw [← s.1,List.map_cons] at len
  rw [← s.2,List.map_cons] at par
  obtain ⟨i,p⟩ := cycle (tips h c t) (ts.map (tips h c)) a b len par
  exact ⟨_,liftAll h c (t :: ts) i i p⟩

private theorem append (xs ys : List Pair) (i j : Q) :
    Span (xs ++ ys) i j ↔ ∃ k, Span xs i k ∧ Span ys k j := by
  induction xs generalizing i with
  | nil => simp [Span]
  | cons t ts ih =>
    rw [List.cons_append,Span]
    constructor
    · rintro ⟨a,b,c⟩
      obtain ⟨k,d,e⟩ := (ih a).mp c
      exact ⟨k,⟨a,b,d⟩,e⟩
    · rintro ⟨k,d,e⟩
      obtain ⟨a,b,c⟩ := d
      exact ⟨a,b,(ih a).mpr ⟨k,c,e⟩⟩

private theorem totals (xs ys : List Pair) :
    odd (xs ++ ys) = (odd xs ^^ odd ys) ∧
    spl (xs ++ ys) = (spl xs ^^ spl ys) := by
  induction xs with
  | nil => simp [odd,spl]
  | cons t ts ih =>
    rw [List.cons_append,odd,spl,ih.1,ih.2,odd,spl,Bool.xor_assoc]
    exact ⟨(show ∀ a b : Bool, (!(a ^^ b)) = ((!a) ^^ b) by decide) _ _,rfl⟩

/-- A list of arbitrary pairs of branches at the successive positions
of a unit-weight cycle. There must be a positive even number of split
positions and an odd total number of positions. -/
theorem returnCycle (xs : List Pair) (len : odd xs = true)
    (par : spl xs = false) (hit : ∃ t ∈ xs, Split t = true) :
    ∃ i, Span xs i i := by
  obtain ⟨t,mem,split⟩ := hit
  obtain ⟨as,bs,rfl⟩ := List.append_of_mem mem
  have a : odd ((t :: bs) ++ as) = true := by
    rw [(totals _ _).1,Bool.xor_comm,← (totals _ _).1]
    exact len
  have b : spl ((t :: bs) ++ as) = false := by
    rw [(totals _ _).2,Bool.xor_comm,← (totals _ _).2]
    exact par
  obtain ⟨i,h⟩ := firstSplit t (bs ++ as) split a b
  obtain ⟨j,s,r⟩ := (append (t :: bs) as i i).mp h
  exact ⟨j,(append as (t :: bs) j j).mpr ⟨i,r,s⟩⟩

end Branches
