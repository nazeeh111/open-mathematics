import Endpoints

/-! A rooted ordered tree is encoded by the excursion to the first child
    (positive length k each way), the child's tree b, and all later visits t.
    Invalid inputs with k=0 are excluded by Fits. -/
namespace Nets
inductive Plan where
  | stop
  | visit (k : Nat) (b t : Plan)
  deriving Repr

open Plan
def Plan.width : Plan → Nat
  | stop => 0
  | visit k b t => k + b.width + k + t.width

def Plan.size : Plan → Nat
  | stop => 0
  | visit _ b t => b.size + t.size + 1

structure Placement where
  s : Int
  p : Plan
  deriving Repr

def Placement.seg (t : Placement) : Span := ⟨t.s,t.s+t.p.width⟩

/-- Conditions at one edge. a,d are the outer ends, b,c are the inner ends. -/
structure Link (w : Word) (a b c d : Int) : Prop where
  len : a < b
  middle : b ≤ c
  equal : b-a = d-c
  parent : w a + w d ≠ 0
  child : w b + w c ≠ 0
  cancel : ∀ i : Int, 0 < i → i < b-a → w (a+i) + w (d-i) = 0

def Leg (w : Word) (s : Int) (k : Nat) (b : Plan) : Prop :=
  Link w s (s+k) (s+k+b.width) (s+k+b.width+k)

def Fits (w : Word) (s : Int) : Plan → Prop
  | stop => True
  | visit k b t => Leg w s k b ∧ Fits w (s+k) b ∧ Fits w (s+k+b.width+k) t
termination_by z => z

variable {w : Word} {s a x : Int} {l k : Nat} {p r b t : Plan} {q : List Bool}

theorem Fits.positive (h : Fits w s p) (hn : p.size > 0) : 0 < p.width := by
  cases p with
  | stop => simp [Plan.size] at hn
  | visit k b t =>
      rw [Fits] at h
      have := h.1.len
      rw [Plan.width]; omega

theorem Fits.empty_size (h : Fits w s p) (hw : p.width = 0) : p = stop := by
  cases p with
  | stop => rfl
  | visit k b t =>
    have := h.positive (by simp [Plan.size])
    omega

/-- Select one visit, retaining both the removed child and the residual plan. -/
inductive Pick : Int → Plan → List Bool → Int → Nat → Plan → Plan → Prop
  | first {s : Int} {k : Nat} {b t : Plan} : Pick s (visit k b t) [] s k b t
  | child {s x : Int} {k l : Nat} {p r b t : Plan} {q : List Bool} : Pick (s+k) p q x l b r →
      Pick s (visit k p t) (false::q) x l b (visit k r t)
  | later {s x : Int} {k l : Nat} {p r b t : Plan} {q : List Bool} : Pick (s+k+p.width+k) t q x l b r →
      Pick s (visit k p t) (true::q) x l b (visit k p r)

structure Sizes (s : Int) (p : Plan) (q : List Bool) (x : Int) (l : Nat) (b r : Plan) : Prop where
  left : s ≤ x
  right : x+l+b.width+l ≤ s+p.width
  width : p.width = r.width + (l+b.width+l)
  size : p.size = r.size + b.size + 1
  address : q.length < p.size

theorem Pick.sizes (h : Pick s p q x l b r) : Sizes s p q x l b r := by
  induction h with
  | first =>
    constructor <;> (try simp only [Plan.size,Plan.width,List.length_nil]) <;> omega
  | child _ ih =>
    obtain ⟨_,_,_,_,_⟩ := ih
    constructor <;> (try simp only [Plan.size,Plan.width,List.length_cons]) <;> omega
  | later _ ih =>
    obtain ⟨_,_,_,_,_⟩ := ih
    constructor <;> (try simp only [Plan.size,Plan.width,List.length_cons]) <;> omega

theorem Pick.parts (h : Pick s p q x l b r) (v : Fits w s p) :
    Leg w x l b ∧ Fits w (x+l) b := by
  induction h with
  | first => rw [Fits] at v; exact ⟨v.1,v.2.1⟩
  | child _ ih => rw [Fits] at v; exact ih v.2.1
  | later _ ih => rw [Fits] at v; exact ih v.2.2

/-- If all selectable visits are short then so is the full tour. -/
theorem Plan.sumBound (p : Plan) (s : Int) (d : Nat)
    (bound : ∀ q x l b r, Pick s p q x l b r → l ≤ d) :
    p.width ≤ p.size*(2*d) := by
  induction p generalizing s with
  | stop => simp [Plan.width]
  | visit k b t ib it =>
    have a := bound [] s k b t Pick.first
    have c := ib (s+k) (fun _ _ _ _ _ hp => bound _ _ _ _ _ (Pick.child hp))
    have e := it (s+k+b.width+k) (fun _ _ _ _ _ hp => bound _ _ _ _ _ (Pick.later hp))
    rw [Plan.width,Plan.size,Nat.add_mul,Nat.one_mul,Nat.add_mul]
    omega

/-- We can use a longest edge, without requiring a small child.
    The average of all the lengths already suffices. -/
theorem chooseLeg {m : Nat} (pos : 0<m) (h : p.size ≤ m)
    (hw : 0 < p.width) (s : Int) :
    ∃ q x l b r, Pick s p q x l b r ∧ p.width ≤ 2*m*l := by
  let u := (p.width - 1)/(2*m)
  have small : u*(2*m) ≤ p.width - 1 := Nat.div_mul_le_self _ _
  have d : 0<2*m := by omega
  apply Classical.byContradiction
  intro no
  have top : p.width ≤ p.size*(2*u) := by
    apply p.sumBound s u
    intro q x l b r hit
    apply (Nat.le_div_iff_mul_le d).mpr
    have miss : ¬ p.width ≤ 2*m*l := fun w => no ⟨q,x,l,b,r,hit,w⟩
    rw [Nat.mul_comm]
    omega
  have f := Nat.le_trans top (Nat.mul_le_mul_right _ h)
  rw [Nat.mul_comm u, Nat.mul_assoc 2 m u, Nat.mul_comm 2, Nat.mul_assoc m u 2,
      Nat.mul_comm u 2] at small
  omega

/-- The deleted visit is restored by its start coordinate alone.
    Passing into a child or to the later visits gives disjoint intervals. -/
def putBack (z : Int) (l : Nat) (b : Plan) (s : Int) : Plan → Plan
  | stop => visit l b stop
  | visit k p t =>
    if z=s then visit l b (visit k p t)
    else if z ≤ s+k+p.width then visit k (putBack z l b (s+k) p) t
    else visit k p (putBack z l b (s+k+p.width+k) t)

theorem Pick.inverse (a : Pick s p q x l b r) (valid : Fits w s p) :
    putBack x l b s r = p := by
  induction a with
  | first =>
    rename_i s k b t
    cases t <;> simp [putBack]
  | @child s x k l p r b t q h ih =>
    rw [Fits] at valid
    obtain ⟨lo,hi,drop,_,_⟩ := h.sizes
    have pos := valid.1.len
    have ne : x ≠ s := by omega
    have inChild : x ≤ s+k+r.width := by omega
    simp only [putBack,ne,if_false,inChild,if_true,ih valid.2.1]
  | @later s x k l p r b t q h ih =>
    rw [Fits] at valid
    have lo := h.sizes.left
    have pos := valid.1.len
    have ne : x ≠ s := by omega
    have after : ¬ x ≤ s+k+p.width := by omega
    simp only [putBack,ne,if_false,after,ih valid.2.2]

end Nets
