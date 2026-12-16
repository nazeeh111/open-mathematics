import Parity
namespace Seven
set_option maxHeartbeats 1000000

/-- A list of rectangles represented by its sizes and overestimates
    of the sets of rows meeting each closed neighbourhood. -/
structure Layer where
  weight : Nat → Profile
  hits : Nat → Nat

def Realizes (c : Paint) (n d : Nat) (r : Layer) (f : Nat → Book) : Prop :=
  ∀ i<n, Valid d (f i) ∧ score c (f i) = r.weight i ∧
    ∀ j<n, (r.hits i).testBit j = false → Cross (f i) (f j)

def Layer.tensor (r s : Layer) : Layer :=
  ⟨fun i => mul (r.weight i) (s.weight i), fun i => r.hits i &&& s.hits i⟩

theorem tensor_ok {c n d e r s f g}
    (hr : Realizes c n d r f) (hs : Realizes c n e s g) :
    Realizes c n (d+e) (r.tensor s) (fun i => times (f i) (g i)) := by
  intro i hi
  have a := hr i hi
  have b := hs i hi
  refine ⟨times_valid a.1 b.1,?_,?_⟩
  · exact (score_times ..).trans (by rw [a.2.1,b.2.1]; rfl)
  · intro j hj hit
    change (r.hits i &&& s.hits i).testBit j = false at hit
    rw [Nat.testBit_and,Bool.and_eq_false_iff] at hit
    apply times_cross a.1 (hr j hj).1
    exact hit.imp (a.2.2 j hj) (b.2.2 j hj)

/-- A column is encoded by a short list of used states, their
    position bitmaps and a selector for each row. -/
structure Column where
  count : Nat
  ref : Nat → Nat
  idAt : Nat → Nat
  occ : Nat → Nat
  touch : Nat → Nat

structure Catalog where
  count : Nat
  weight : Nat → Profile
  apart : Nat → Nat → Bool

def Catalog.sound (a : Catalog) (c : Paint) (d : Nat) (s : Nat → Book) :=
  ∀ i<a.count, Valid d (s i) ∧ score c (s i) = a.weight i ∧
    ∀ j<a.count, a.apart i j = true → Cross (s i) (s j)

def Column.entry (p : Column) (i : Nat) := p.ref (p.idAt i)
def Column.layer (p : Column) (a : Catalog) : Layer :=
  ⟨fun i => a.weight (p.entry i),fun i => p.touch (p.idAt i)⟩

def Column.rowOK (p : Column) (i : Nat) : Bool :=
  decide (p.idAt i < p.count) && (p.occ (p.idAt i)).testBit i

def Column.cover (p : Column) (a : Catalog) (u v : Nat) : Bool :=
  a.apart (p.ref u) (p.ref v) ||
    Nat.beq (p.touch u &&& p.occ v) (p.occ v)

def Column.labelOK (p : Column) (a : Catalog) (u : Nat) : Bool :=
  decide (p.ref u < a.count) && (List.range' 0 p.count).all (p.cover a u)

theorem column_ok {a : Catalog} {c d s} (hs : a.sound c d s)
    {n : Nat} (p : Column)
    (lab : ∀ u<p.count, p.labelOK a u = true)
    (row : ∀ i<n, p.rowOK i = true) :
    Realizes c n d (p.layer a) (fun i => s (p.entry i)) := by
  have labels {u} (hu : u<p.count) := lab u hu
  simp only [Column.labelOK, Bool.and_eq_true, decide_eq_true_eq,List.all_eq_true] at labels
  simp only [Column.rowOK,Bool.and_eq_true,decide_eq_true_eq] at row
  intro i hi
  have lu := labels (row i hi).1
  have ok := hs _ lu.1
  refine ⟨ok.1,ok.2.1,?_⟩
  intro j hj hfalse
  have lv := labels (row j hj).1
  apply ok.2.2 _ lv.1
  have m : p.idAt j ∈ List.range' 0 p.count :=
    List.mem_range'.mpr ⟨_, (row j hj).1,by simp⟩
  have h := lu.2 _ m
  simp only [Column.cover,Bool.or_eq_true,Nat.beq_eq] at h
  apply h.resolve_right
  intro e
  have eq := congrArg (fun w : Nat => w.testBit j) e
  change (p.touch (p.idAt i)).testBit j = false at hfalse
  simp only [Nat.testBit_and, hfalse, (row j hj).2] at eq
  contradiction

def sums (f : Nat → Profile) (lo n : Nat) :=
  (List.range' lo n).foldr (fun i => plus (f i)) zero

theorem sums_append (f : Nat → Profile) (lo r s : Nat) :
    sums f lo (r+s) = plus (sums f lo r) (sums f (lo+r) s) := by
  induction r generalizing lo with
  | zero => simp [sums,plus,zero]
  | succ r ih =>
    rw [Nat.succ_add]
    unfold sums
    rw [List.range'_succ,List.range'_succ,List.foldr_cons,List.foldr_cons]
    have h := ih (lo+1)
    unfold sums at h
    rw [h,plus_assoc]
    rw [show lo+1+r = lo+r.succ by omega]

theorem score_many {n : Nat} {f : Nat → Book} {c : Paint} {w : Nat → Profile}
    (hw : ∀ i<n, score c (f i) = w i) :
    score c (many n f) = sums w 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have add : many (n+1) f = many n f ++ f n := by
      simp [many,List.range_succ]
    rw [add,score_app,ih (fun i hi => hw i (by omega)),hw n (by omega),sums_append]
    simp [sums,plus,zero]

def Layer.isolated (p : Layer) (i : Nat) : Bool :=
  Nat.beq (p.hits i) (2^i)

theorem certify {c n d r f} (h : Realizes c n d r f)
    (iso : ∀ i<n, r.isolated i = true)
    {w : Profile} (num : sums r.weight 0 n = w) :
    Valid d (many n f) ∧ score c (many n f) = w := by
  refine ⟨many_ok (fun i hi => (h i hi).1) ?_,?_⟩
  · intro i hi j hj lt
    apply (h i hi).2.2 j hj
    have hi' := iso i hi
    simp only [Layer.isolated,Nat.beq_eq] at hi'
    rw [hi', Nat.testBit_two_pow]
    exact decide_eq_false (by omega)
  · exact (score_many (fun i hi => (h i hi).2.1)).trans num

/-- Assemble a proof by chunks. The split ensures every required index occurs. -/
def holds (test : Nat → Bool) (lo n : Nat) : Prop :=
  ∀ i, lo≤i → i<lo+n → test i = true

theorem holds_of_all {test : Nat → Bool} {lo n : Nat}
    (h : (List.range' lo n).all test = true) :
    holds test lo n := by
  intro i h₁ h₂
  exact List.all_eq_true.mp h i (List.mem_range'.mpr ⟨i-lo,by omega,by omega⟩)

theorem holds_cat {test lo m n} (a : holds test lo m) (b : holds test (lo+m) n) :
    holds test lo (m+n) := by
  intro i h₁ h₂
  by_cases lt : i<lo+m
  · exact a i h₁ lt
  · exact b i (by omega) (by omega)

theorem from_zero {test n} (a : holds test 0 n) :
    ∀ i<n, test i = true := fun i hi => a i (Nat.zero_le _) (by omega)

end Seven
