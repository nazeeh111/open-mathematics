import CyclicChart

/-!
# Counting visits to the interval algorithm's loops

The measured version charges every candidate index even if an earlier
alternative succeeds. Each scan charges one visit per index, plus
visits to any nested scan. The array builder charges one visit per cell in
addition to that cell's scans. The value is proved equal to the
executable at each step. This counts loop iterations, not Lean VM steps.
-/
namespace Morgan.Chart.Work

structure Measured (α : Type) where
  value : α
  visits : Nat

def probe (p : Nat → Measured Bool) : Nat → Measured Bool
  | 0 => ⟨false,0⟩
  | n+1 =>
    let a := probe p n
    let b := p n
    ⟨a.value || b.value, a.visits + (b.visits+1)⟩

def loop (n : Nat) (p : Nat → Bool) := probe (fun k => ⟨p k,0⟩) n

theorem probe_value (p : Nat → Measured Bool) (n : Nat) :
    (probe p n).value=scan n (fun i => (p i).value) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [probe,ih,scan,List.range_succ]

theorem probe_bound (p : Nat → Measured Bool) (n K : Nat)
    (h : ∀ i, i<n → (p i).visits≤K) : (probe p n).visits≤n*(K+1) := by
  induction n with
  | zero => simp [probe]
  | succ n ih =>
    rw [probe,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i a => h i (by omega)))
      (Nat.add_le_add_right (h n (by omega)) 1)

@[simp] theorem loop_value (n : Nat) (p : Nat → Bool) :
    (loop n p).value=scan n p := probe_value _ n

@[simp] theorem loop_visits (n : Nat) (p : Nat → Bool) :
    (loop n p).visits=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [loop,probe] at *;exact ih

def build {α : Type} (p : Nat → Measured α) : Nat → Measured (Array α)
  | 0 => ⟨#[],0⟩
  | n+1 =>
    let a := build p n
    let b := p n
    ⟨a.value.push b.value,a.visits+(b.visits+1)⟩

theorem build_size {α : Type} (p : Nat → Measured α) (n : Nat) :
    (build p n).value.size=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [build,ih]

theorem build_at {α : Type} (p : Nat → Measured α) (n i : Nat)
    (h : i<(build p n).value.size) : (build p n).value[i]=(p i).value := by
  induction n with
  | zero => rw [build_size] at h;omega
  | succ n ih =>
    have e := build_size p n
    have hn : i<n+1 := by rwa [build_size] at h
    simp only [build,Array.getElem_push]
    split
    next a => exact ih a
    next _ => rw [show i=n by omega]

theorem build_value {α : Type} (p : Nat → Measured α) (n : Nat) :
    (build p n).value=Array.ofFn (fun i : Fin n => (p i.val).value) := by
  apply Array.ext
  · simp [build_size]
  intro i h _
  rw [Array.getElem_ofFn]
  exact build_at p n i h

theorem build_bound {α : Type} (p : Nat → Measured α) (n K : Nat)
    (h : ∀ i, i<n → (p i).visits≤K) : (build p n).visits≤n*(K+1) := by
  induction n with
  | zero => simp [build]
  | succ n ih =>
    rw [build,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i a => h i (by omega)))
      (Nat.add_le_add_right (h n (by omega)) 1)

def boundedCell (t : Tape) (Z A : Test) (s : Slice) : Measured Bool :=
  let b := s.letter t (s.len-1)
  let a := loop s.len (branch t Z A s)
  ⟨if s.len=0 then false else
    ((s.len == 1) && (b == 2)) ||
    (decide (b<2) && A s.init) ||
    (decide (1<s.len) && decide (b<2) && (s.letter t 0 == b) &&
      A s.init.tail && Z s.init.tail) ||
    a.value, a.visits⟩

def endCell (t : Tape) (Z A E : Test) (p : Bool) (s : Slice) : Measured Bool :=
  let a := loop s.len fun k =>
    piece t Z A p (s.take (k+1)) && E (s.drop (k+1))
  ⟨(s.len==0) || a.value,a.visits⟩

def cell (t : Tape) (Z : Test) (b : Rows) (s : Slice) : Measured Answer :=
  let a := boundedCell t Z (bounded b) s
  let u := endCell t Z (bounded b) (exterior b false) false s
  let f := endCell t Z (bounded b) (exterior b true) true s
  ⟨⟨a.value,u.value,f.value⟩,a.visits+u.visits+f.visits⟩

theorem cell_value (t : Tape) (Z : Test) (b : Rows) (s : Slice) :
    (cell t Z b s).value=answer t Z b s := by
  simp only [cell,boundedCell,endCell,loop_value,answer,cap,parts]

theorem cell_visits (t : Tape) (Z : Test) (b : Rows) (s : Slice) :
    (cell t Z b s).visits=3*s.len := by
  simp only [cell,boundedCell,endCell,loop_visits]
  omega

end Morgan.Chart.Work
