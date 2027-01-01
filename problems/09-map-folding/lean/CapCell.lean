import OrientedSlice

/-! Boolean cells for the bounded grammar. Range scans have an explicit
number of candidate indices. The two orientations share the same rules. -/
namespace Morgan.Chart
open DiskWords
abbrev Test := Slice → Bool

def scan (n : Nat) (p : Nat → Bool) : Bool := (List.range n).any p

theorem scan_true {n : Nat} {p : Nat → Bool} :
    scan n p=true ↔ ∃ k, k<n ∧ p k=true := by simp [scan,List.any_eq_true]

def Slice.init (s : Slice) := s.take (s.len-1)
def Slice.tail (s : Slice) := s.drop 1

@[simp] theorem Slice.len_init (s : Slice) : s.init.len=s.len-1 := rfl
@[simp] theorem Slice.len_tail (s : Slice) : s.tail.len=s.len-1 := rfl

def branch (t : Tape) (Z A : Test) (s : Slice) (k : Nat) : Bool :=
  let l := s.take k
  let r := s.drop (k+1)
  let x := (s.tail.take k).flip
  let y := (s.init.drop k).flip
  ((s.letter t k == 3) && A l && A r && Z r) ||
  ((s.letter t (s.len-1) == 3) && A (s.init.take k) && A y && Z y) ||
  ((s.letter t 0 == 3) && A x && A (s.tail.drop k) && Z s)

def cap (t : Tape) (Z A : Test) (s : Slice) : Bool :=
  if s.len=0 then false else
  let b := s.letter t (s.len-1)
  ((s.len == 1) && (b == 2)) ||
  (decide (b<2) && A s.init) ||
  (decide (1<s.len) && decide (b<2) && (s.letter t 0 == b) &&
    A s.init.tail && Z s.init.tail) ||
  scan s.len (branch t Z A s)

def Balanced (t : Tape) (L : Nat) (Z : Test) : Prop :=
  ∀ s : Slice, s.Fits L → (Z s=true ↔ flow true (s.read t)=0)

def Available (t : Tape) (L n : Nat) (A : Test) : Prop :=
  ∀ s : Slice, s.Fits L → s.len<n → (A s=true ↔ Plain (s.read t))

variable {L : Nat} {t : Tape} {s : Slice} {A Z : Test}
variable {k : Nat} {x y : Text}

theorem rise_test (a : Plain x) (y : Text) :
    flow true (3::(x.reverse++y))=flow true x+flow true y := by
  obtain ⟨_,c⟩ := a.fill
  rw [flow]
  change 0+flow false (x.reverse++y)=_
  rw [Int.zero_add,flow_app,run_back c.endSign,← c.endSign,flow_back]

theorem branch_sound (u : Balanced t L Z) (v : Available t L s.len A)
    (h : s.Fits L) (b : k<s.len) (e : branch t Z A s k=true) :
    Plain (s.read t) := by
  have f := h.take (show s.len-1≤s.len by omega)
  have g := h.drop (show 1≤s.len by omega)
  have i : k ≤ s.init.len := by simp;omega
  have j : k ≤ s.tail.len := by simp;omega
  have r := h.drop (show k+1≤s.len by omega)
  have l := h.take (Nat.le_of_lt b)
  change s.init.Fits L at f
  change s.tail.Fits L at g
  simp only [branch,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at e
  rw [or_assoc] at e
  rcases e with ⟨⟨⟨c,a⟩,d⟩,z⟩|⟨⟨⟨c,a⟩,d⟩,z⟩|⟨⟨⟨c,a⟩,d⟩,z⟩
  · rw [s.pivot t b,c]
    exact .split ((v _ l b).mp a) ((v _ r (by simp;omega)).mp d) ((u _ r).mp z)
  · have q := (f.drop i).flip
    have m := (v _ q (by simp;omega)).mp d
    have w := (u _ q).mp z
    rw [s.right t (by omega),c]
    change Plain (s.init.read t++[3])
    rw [s.init.split t i]
    simpa only [Slice.read_flip,List.reverse_reverse] using
      (Plain.lower ((v _ (f.take i) b).mp a) m w)
  have q := (g.take j).flip
  have m := (v _ q b).mp a
  have n := (v _ (g.drop j) (by simp;omega)).mp d
  have w := (u _ h).mp z
  have eq : s.read t=3::(((s.tail.take k).flip.read t).reverse++(s.tail.drop k).read t) := by
    rw [s.left t (by omega),c,Slice.read_flip,List.reverse_reverse,←s.tail.split t j]
    rfl
  rw [eq,rise_test m] at w
  rw [eq]
  exact .raise m n w

theorem cap_sound (u : Balanced t L Z) (v : Available t L s.len A)
    (h : s.Fits L) (e : cap t Z A s=true) : Plain (s.read t) := by
  have p : 0<s.len := Nat.pos_of_ne_zero (fun a => by simp [cap,a] at e)
  have f : s.init.Fits L := h.take (by omega)
  simp only [cap,if_neg (Nat.ne_of_gt p),Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq] at e
  rw [or_assoc,or_assoc] at e
  rcases e with ⟨i,c⟩|⟨b,a⟩|⟨⟨⟨⟨q,b⟩,d⟩,a⟩,z⟩|r
  · rw [show s.len-1=0 by omega] at c
    rw [s.one t i,c]
    exact .leaf
  · rw [s.right t p]
    exact .skip ((v _ f (by simp;omega)).mp a) b
  · have g : s.init.tail.Fits L := f.drop (by simp;omega)
    have t0 : s.init.letter t 0=s.letter t 0 := by
      cases l : s.back <;> simp [Slice.init,Slice.letter,Slice.take,l] <;> congr 1 <;> omega
    rw [s.right t p]
    change Plain (s.init.read t++[_])
    rw [s.init.left t (by simp;omega),t0,d,List.cons_append]
    exact .pass ((v _ g (by simp;omega)).mp a) b ((u _ g).mp z)
  obtain ⟨k,b,g⟩ := scan_true.mp r
  exact branch_sound u v h b g

end Morgan.Chart
