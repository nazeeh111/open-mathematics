import HeightLanguage

/-!
# Permuting the two public input layouts

In the original bit word visit cells in row order and emit east, then
south, when the edge exists. In the grouped list put all south edges
first, then all east edges, in row order within each group. The latter
is the convention of the joint Map Folding project's formal abstract.

These formulas work at every positive height and width. They include
the single-column case and the last (short) row. Indices start at zero.
-/
namespace MapFormats

def count (h n : Nat) := (h-1)*n+h*(n-1)

def south (n i j : Nat) := i*(2*n-1)+2*j+(if j+1<n then 1 else 0)
def east (h n i j : Nat) := i*(2*n-1)+(if i+1<h then 2*j else j)
def horizontal (n i j : Nat) := i*n+j
def vertical (h n i j : Nat) := (h-1)*n+i*(n-1)+j

/-- Given a grouped position, which position in the raw word supplies it? -/
def rawIndex (h n k : Nat) :=
  let z := k-(h-1)*n
  if k<(h-1)*n then south n (k/n) (k%n)
  else east h n (z/(n-1)) (z%(n-1))

/-- Given a raw position, which position in the grouped list supplies it?
    In a full row the very last seam edge has even index within the row. -/
def listIndex (h n k : Nat) :=
  let i := k/(2*n-1)
  let t := k%(2*n-1)
  if i+1<h then
    if t%2=1 ∨ t+1=2*n-1 then horizontal n i (t/2)
    else vertical h n i (t/2)
  else vertical h n i t

variable {h n i j k : Nat}

theorem sizes (p : 0<h) (q : 0<n) :
    count h n = (h-1)*(2*n-1)+(n-1) ∧
    count h n + h = (2*h-1)*n := by
  cases h with
  | zero => omega
  | succ h =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [count,Nat.succ_sub_one,Nat.mul_succ,Nat.succ_mul]
      simp only [Nat.zero_mul,Nat.add_mul,Nat.mul_add]
      omega

private theorem split (i j d : Nat) (b : j<d) :
    (i*d+j)/d=i ∧ (i*d+j)%d=j := by
  have p : 0<d := by omega
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ p,Nat.div_eq_of_lt b,Nat.zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b]
  exact ⟨rfl,rfl⟩

private theorem rect {d r : Nat} (a : i<r) (b : j<d) : i*d+j < r*d := by
  have l := Nat.mul_le_mul_right d (show i+1≤r from a)
  rw [Nat.succ_mul] at l
  omega

theorem south_pos (a : i+1<h) (b : j<n) :
    south n i j < count h n ∧ horizontal n i j < count h n ∧
    rawIndex h n (horizontal n i j)=south n i j ∧
    listIndex h n (south n i j)=horizontal n i j := by
  have hi : i<h-1 := by omega
  have l : horizontal n i j < (h-1)*n := rect hi b
  let t := 2*j+(if j+1<n then 1 else 0)
  have t1 : t<2*n-1 := by unfold t;split <;> omega
  have x : south n i j=i*(2*n-1)+t := Nat.add_assoc _ _ _
  refine ⟨?_,Nat.lt_of_lt_of_le l (Nat.le_add_right _ _),?_,?_⟩
  · rw [x,(sizes (by omega) (by omega)).1]
    exact Nat.lt_of_lt_of_le (rect hi t1) (Nat.le_add_right _ _)
  · rw [rawIndex,if_pos l]
    unfold horizontal
    rw [(split i j n b).1,(split i j n b).2]
  have c : t%2=1 ∨ t+1=2*n-1 := by unfold t;split <;> omega
  have d : t/2=j := by unfold t;split <;> omega
  simp only [listIndex,x,(split i t _ t1).1,(split i t _ t1).2,if_pos a,if_pos c,d]

theorem east_pos (a : i<h) (b : j+1<n) :
    east h n i j < count h n ∧ vertical h n i j < count h n ∧
    rawIndex h n (vertical h n i j)=east h n i j ∧
    listIndex h n (east h n i j)=vertical h n i j := by
  have bj : j<n-1 := by omega
  have l := rect a bj
  have k : vertical h n i j=(h-1)*n+(i*(n-1)+j) := Nat.add_assoc _ _ _
  let t := if i+1<h then 2*j else j
  have t1 : t<2*n-1 := by unfold t;split <;> omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [(sizes (by omega) (by omega)).1,east]
    split
    next u =>
      have x : i<h-1 := by omega
      exact Nat.lt_of_lt_of_le (rect x (by omega)) (Nat.le_add_right _ _)
    next u => rw [show i=h-1 by omega];omega
  · rw [k,count];omega
  · simp only [k,rawIndex,if_neg (show ¬ (h-1)*n+(i*(n-1)+j)<(h-1)*n by omega),
      Nat.add_sub_cancel_left,(split i j _ bj).1,(split i j _ bj).2]
  have e : east h n i j=i*(2*n-1)+t := rfl
  simp only [listIndex,e,(split i t _ t1).1,(split i t _ t1).2]
  unfold t
  split
  next hi =>
    rw [if_neg (show ¬ ((2*j)%2=1 ∨ 2*j+1=2*n-1) by omega),show 2*j/2=j by omega]
  rfl


/-- Every position is accounted for. The short last row contains
    only vertical creases. -/
theorem raw_cases (p : 0<h) (q : 0<n) (k0 : k<count h n) :
    (∃ i j, i+1<h ∧ j<n ∧ k=south n i j) ∨
    (∃ i j, i<h ∧ j+1<n ∧ k=east h n i j) := by
  let d := 2*n-1
  let r := k/d
  let t := k%d
  have b : t<d := Nat.mod_lt _ (by unfold d;omega)
  have e : k=r*d+t := by unfold r t;rw [Nat.mul_comm,Nat.div_add_mod]
  have l : k < (h-1)*d+(n-1) := by rw [(sizes p q).1] at k0;exact k0
  by_cases u : r+1<h
  · have b' : t<2*n-1 := b
    by_cases c : t%2=1 ∨ t+1=2*n-1
    · refine Or.inl ⟨r,t/2,u,by omega,?_⟩
      change k=r*d+2*(t/2)+(if t/2+1<n then 1 else 0)
      split <;> omega
    refine Or.inr ⟨r,t/2,by omega,by omega,?_⟩
    rw [east,if_pos u]
    change k=r*d+2*(t/2)
    omega
  have v : r=h-1 := by
    by_cases a : h≤r
    · have z := Nat.mul_le_mul_right d (show (h-1)+1≤r by omega)
      rw [Nat.succ_mul] at z
      have x : n≤d := by unfold d;omega
      omega
    omega
  rw [v] at e
  refine Or.inr ⟨h-1,t,by omega,by omega,?_⟩
  rw [east,if_neg (by omega)]
  exact e

theorem list_cases (_p : 0<h) (q : 0<n) (k0 : k<count h n) :
    (∃ i j, i+1<h ∧ j<n ∧ k=horizontal n i j) ∨
    (∃ i j, i<h ∧ j+1<n ∧ k=vertical h n i j) := by
  by_cases a : k<(h-1)*n
  · have u := (Nat.div_lt_iff_lt_mul q).mpr a
    refine Or.inl ⟨k/n,k%n,by omega,Nat.mod_lt _ q,?_⟩
    rw [horizontal,Nat.mul_comm,Nat.div_add_mod]
  unfold count at k0
  let z := k-(h-1)*n
  have u : z<h*(n-1) := by unfold z;omega
  have v : 0<n-1 := by
    by_cases l : n=1
    · rw [l] at u;simp at u
    omega
  have t := Nat.mod_lt z v
  have e : z=z/(n-1)*(n-1)+z%(n-1) := by rw [Nat.mul_comm,Nat.div_add_mod]
  refine Or.inr ⟨z/(n-1),z%(n-1),(Nat.div_lt_iff_lt_mul v).mpr u,by omega,?_⟩
  rw [vertical,Nat.add_assoc,←e]
  unfold z
  omega

theorem from_raw (p : 0<h) (q : 0<n) (l : k<count h n) :
    listIndex h n k<count h n ∧ rawIndex h n (listIndex h n k)=k := by
  rcases raw_cases p q l with ⟨i,j,a,b,t⟩|⟨i,j,a,b,t⟩
  · obtain ⟨_,x,y,z⟩ := south_pos a b
    rw [t,z];exact ⟨x,y⟩
  obtain ⟨_,x,y,z⟩ := east_pos a b
  rw [t,z];exact ⟨x,y⟩

theorem from_list (p : 0<h) (q : 0<n) (l : k<count h n) :
    rawIndex h n k<count h n ∧ listIndex h n (rawIndex h n k)=k := by
  rcases list_cases p q l with ⟨i,j,a,b,t⟩|⟨i,j,a,b,t⟩
  · obtain ⟨x,_,y,z⟩ := south_pos a b
    rw [t,y];exact ⟨x,z⟩
  obtain ⟨x,_,y,z⟩ := east_pos a b
  rw [t,y];exact ⟨x,z⟩

end MapFormats
