import Switch

/-! Compose arbitrary runs of nonsplit positions with one or two
specially chosen positions. No bound on branch size or cycle length. -/
namespace Branches

def Opening (t : Pair) (a b : Q) :=
  Available t.1 a ∧ Available t.2 b

def Head (a b : Q) := a = b ∨ parity a ≠ parity b

def Move (a b : Q) (t : Pair) :=
  ∃ c d, Opening t c d ∧ Together a b c d

def Unsplit (t : Pair) : Prop := total t.1 = total t.2
def Initial (t : Pair) : Prop := baseBit t.1 ≠ baseBit t.2

def Mark (t : Pair) := mixed t.1 ^^ mixed t.2
def form (t : Pair) := Mark t ^^ total t.1
def motion (t : Pair) := plain (value t.1) (value t.2)

def Walk : List Pair → Q → Q → Prop
  | [], i, j => i = j
  | t :: ts, i, j => ∃ k, Realized t i k ∧ Walk ts k j

def Total (ts : List Pair) := ts.foldr (fun t u => form t ^^ u) false
def Len (ts : List Pair) := ts.foldr (fun _ u => !u) false
def net (ts : List Pair) := ts.foldr (fun t u => plus (motion t) u) 0

theorem basic (t : Pair) : Opening t (value t.1) (value t.2) :=
  ⟨(tree _).2,(tree _).2⟩

theorem arc (ts : List Pair) (h : ∀ t ∈ ts, Unsplit t) (i : Q) :
    Walk ts i (plus i (net ts)) := by
  induction ts generalizing i with
  | nil => exact (zeroPlus i).symm
  | cons t ts ih =>
    have g : parity (value t.1) = parity (value t.2) := by
      rw [(tree _).1,(tree _).1]
      exact h t (by simp)
    have u := carry _ _ g i
    refine ⟨_,atPort t _ _ u,?_⟩
    have r := ih (fun v z => h v (by simp [z])) (plus i (motion t))
    rw [plusAssoc] at r
    exact r

theorem joinWalk {xs ys : List Pair} {i j k : Q}
    (h : Walk xs i j) (g : Walk ys j k) : Walk (xs ++ ys) i k := by
  induction xs generalizing i with
  | nil =>
    change i = j at h
    rw [h,List.nil_append]
    exact g
  | cons t ts ih =>
    obtain ⟨w,u,v⟩ := h
    exact ⟨w,u,ih v⟩

/-- A second usable position gives closure for arbitrary intervening arcs. -/
theorem around {t : Pair} {ts : List Pair} {a b : Q} (p : Opening t a b)
    (u : ∀ s ∈ ts, Unsplit s) (m : ∃ r ∈ ts, Move a b r) :
    ∃ i, Walk (t :: ts) i i := by
  obtain ⟨r,mem,c,d,q,g⟩ := m
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem mem
  obtain ⟨i,j,h1,h2⟩ := twoPorts _ _ _ _ g (net xs) (net ys)
  refine ⟨i,j,usePort p.1 p.2 h1,?_⟩
  have f := arc xs (fun s e => u s (by simp [e])) j
  have l := arc ys (fun s e => u s (by simp [e])) (plus i (net ys))
  rw [undoPlus] at l
  have rwalk : Walk (r :: ys) (plus j (net xs)) i :=
    ⟨_,usePort q.1 q.2 h2,l⟩
  exact joinWalk f rwalk

theorem adjusted {t : Pair} (h : Unsplit t)
    (g : CanChange t.1 ∨ CanChange t.2) :
    ∃ c d, Opening t c d ∧ parity c ≠ parity d := by
  cases g with
  | inl l =>
    obtain ⟨c,x,y⟩ := l
    refine ⟨c,value t.2,⟨x,(basic t).2⟩,?_⟩
    rw [(tree _).1,← (show total t.1 = total t.2 from h)]
    exact y
  | inr r =>
    obtain ⟨d,x,y⟩ := r
    refine ⟨value t.1,d,⟨(basic t).1,x⟩,?_⟩
    rw [(tree _).1,show total t.1 = total t.2 from h]
    exact Ne.symm y

theorem markEq (t : Pair) (h : Unsplit t) (g : Initial t)
    (a : ¬ CanChange t.1) (b : ¬ CanChange t.2) :
    (value t.1 == value t.2) = Mark t := by
  have r : parity (value t.1) = parity (value t.2) := by
    rw [(tree _).1,(tree _).1]
    exact h
  have v : ∀ i j : Q, parity i = parity j → (i == j) = (!(low i ^^ low j)) := by
    decide +kernel
  rw [v _ _ r,firstBit _ a,firstBit _ b,Mark]
  exact (show ∀ r s u v : Bool, r ≠ s →
    (!(r ^^ u ^^ (s ^^ v))) = (u ^^ v) by decide) _ _ _ _ g

theorem markedHead {t : Pair} (h : Unsplit t) (g : Initial t) (m : Mark t = true) :
    ∃ a b, Opening t a b ∧ Head a b := by
  by_cases z : CanChange t.1 ∨ CanChange t.2
  · obtain ⟨a,b,p,l⟩ := adjusted h z
    exact ⟨a,b,p,Or.inr l⟩
  · have l := markEq t h g (fun f => z (.inl f)) (fun f => z (.inr f))
    rw [m] at l
    exact ⟨_,_,basic t,Or.inl (eq_of_beq l)⟩

theorem noMove {a b : Q} (p : Head a b) (t : Pair)
    (h : Unsplit t) (g : Initial t) (k : ¬ Move a b t) :
    Cost (parity a) (motion t) = (form t ^^ parity a) ∧
    (parity a ≠ parity b → low (motion t) = true) := by
  have z : ¬ (CanChange t.1 ∨ CanChange t.2) := by
    intro z
    obtain ⟨c,d,f,r⟩ := adjusted h z
    apply k
    refine ⟨c,d,f,?_⟩
    rcases p with e|e
    · exact Or.inr ⟨e,Or.inl r⟩
    · exact Or.inl ⟨e,Or.inl r⟩
  have v := markEq t h g (fun f => z (.inl f)) (fun f => z (.inr f))
  have q : parity (value t.1) = parity (value t.2) := by
    rw [(tree _).1,(tree _).1]
    exact h
  have r := charge a b _ _ p q (fun e => k ⟨_,_,basic t,e⟩)
  rw [v,(tree t.1).1] at r
  exact r

theorem tally {a b : Q} (p : Head a b) (ts : List Pair)
    (h : ∀ t ∈ ts, Unsplit t) (g : ∀ t ∈ ts, Initial t)
    (k : ¬ ∃ t ∈ ts, Move a b t) :
    Cost (parity a) (net ts) = (Total ts ^^ (Len ts && parity a)) ∧
    (parity a ≠ parity b → low (net ts) = Len ts) := by
  induction ts with
  | nil => simp [Total,Len,net,costZero,low]
  | cons t ts ih =>
    obtain ⟨x,y⟩ := noMove p t (h _ (by simp)) (g _ (by simp))
      (fun u => k ⟨t,by simp,u⟩)
    obtain ⟨c,d⟩ := ih (fun s v => h s (by simp [v]))
      (fun s v => g s (by simp [v])) (fun ⟨s,u,v⟩ => k ⟨s,by simp [u],v⟩)
    change Cost (parity a) (plus (motion t) (net ts)) =
        ((form t ^^ Total ts) ^^ ((!(Len ts)) && parity a)) ∧
      (parity a ≠ parity b → low (plus (motion t) (net ts)) = (!(Len ts)))
    rw [costPlus,x,c]
    constructor
    · exact (show ∀ x y u l : Bool, (x ^^ u ^^ (y ^^ (l && u))) =
        (x ^^ y ^^ ((!l) && u)) by decide) _ _ _ _
    · intro ne
      rw [show ∀ a b : Q, low (plus a b) = (low a ^^ low b) by decide +kernel,y ne,d ne]
      cases Len ts <;> rfl

theorem pairedShore (t : Pair) (ts : List Pair) (u : Unsplit t) (s : Initial t)
    (m : Mark t = true) (h : ∀ r ∈ ts, Unsplit r) (g : ∀ r ∈ ts, Initial r)
    (even : Len ts = false) (odd : Total ts = true) :
    ∃ i, Walk (t :: ts) i i := by
  obtain ⟨a,b,l,p⟩ := markedHead u s m
  by_cases k : ∃ r ∈ ts, Move a b r
  · exact around l h k
  obtain ⟨c,d⟩ := tally p ts h g k
  rw [even,odd] at c
  rw [even] at d
  have f : ∃ i j : Q, Port a b i j ∧ plus j (net ts) = i := by
    rcases p with e|e
    · subst b; exact closeEqual _ _ c
    · have z := d e
      rw [Cost,z] at c
      simp only [Bool.false_and, Bool.xor_false] at c
      exact closeSplit _ _ _ e z c
  obtain ⟨i,j,v,w⟩ := f
  have r := arc ts h j
  rw [w] at r
  exact ⟨i,j,usePort l.1 l.2 v,r⟩

theorem oddShore (t : Pair) (ts : List Pair) (d : ¬ Unsplit t)
    (h : ∀ r ∈ ts, Unsplit r)
    (m : ∃ r ∈ ts, Initial r ∧ Mark r = true) :
    ∃ i, Walk (t :: ts) i i := by
  have f : parity (value t.1) ≠ parity (value t.2) := by
    rw [(tree _).1,(tree _).1]
    exact d
  apply around (basic t) h
  obtain ⟨r,v,i,g⟩ := m
  obtain ⟨c,e,x,p⟩ := markedHead (h r v) i g
  exact ⟨r,v,c,e,x,Or.inl ⟨f,Or.symm (show c = e ∨ parity c ≠ parity e from p)⟩⟩

end Branches
