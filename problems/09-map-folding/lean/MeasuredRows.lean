import MeasuredScans

/-! Count row allocations, the two orientations of each cell and the
prefix pass. The two-dimensional array itself has exactly m(2m+1)
positions, where m is the length of one perimeter. -/
namespace Morgan.Chart.Work

def slot (t : Tape) (Z : Test) (L n : Nat) (b : Rows) (i : Nat) : Measured Both :=
  if i+n≤L then
    let a := cell t Z b ⟨i,n,false⟩
    let f := cell t Z b ⟨i,n,true⟩
    ⟨⟨a.value,f.value⟩,a.visits+f.visits⟩
  else ⟨default,0⟩

def row (t : Tape) (Z : Test) (L n : Nat) (b : Rows) :=
  build (slot t Z L n b) (L+1)

theorem row_value (t : Tape) (Z : Test) (L n : Nat) (b : Rows) :
    (row t Z L n b).value=fillRow t Z L n b := by
  rw [row,build_value,fillRow]
  congr 1
  funext i
  simp only [slot]
  split <;> simp only [cell_value]

theorem row_bound (t : Tape) (Z : Test) (L n : Nat) (b : Rows) :
    (row t Z L n b).visits≤(L+1)*(6*n+1) := by
  apply build_bound
  intro i _
  rw [slot]
  split
  · simp only [cell_visits];omega
  exact Nat.zero_le _

def grid (t : Tape) (Z : Test) (L : Nat) : Nat → Measured Rows
  | 0 => ⟨#[],0⟩
  | n+1 =>
    let b := grid t Z L n
    let r := row t Z L n b.value
    ⟨b.value.push r.value,b.visits+(r.visits+1)⟩

theorem grid_value (t : Tape) (Z : Test) (L n : Nat) :
    (grid t Z L n).value=tabulate t Z L n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [grid,row_value,ih,tabulate]

theorem grid_bound (t : Tape) (Z : Test) (L n m : Nat) (l : n≤m) :
    (grid t Z L n).visits≤n*((L+1)*(6*m+1)+1) := by
  induction n with
  | zero => simp [grid]
  | succ n ih =>
    rw [grid,Nat.succ_mul]
    apply Nat.add_le_add (ih (by omega))
    apply Nat.add_le_add_right
    apply Nat.le_trans (row_bound t Z L n _)
    exact Nat.mul_le_mul_left _ (by omega)

def prefixPass (t : Tape) : Nat → Measured (Array State)
  | 0 => ⟨#[⟨true,0⟩],1⟩
  | n+1 =>
    let a := prefixPass t n
    ⟨a.value.push (a.value[n]!.advance (t n)),a.visits+1⟩

theorem prefix_value (t : Tape) (L : Nat) :
    (prefixPass t L).value=totals t L ∧ (prefixPass t L).visits=L+1 := by
  induction L with
  | zero => exact ⟨rfl,rfl⟩
  | succ L ih => simp [prefixPass,ih.1,ih.2,totals]

def computed (t : Tape) (m : Nat) : Measured Rows :=
  let a := prefixPass t (2*m)
  let b := grid t (balanced a.value) (2*m) m
  ⟨b.value,a.visits+b.visits⟩

theorem computed_value (t : Tape) (m : Nat) :
    (computed t m).value=table t (2*m) m := by
  simp only [computed,grid_value,(prefix_value t (2*m)).1,table]

theorem computed_bound (t : Tape) (m : Nat) :
    (computed t m).visits≤2*m+1+m*((2*m+1)*(6*m+1)+1) := by
  simp only [computed,(prefix_value t (2*m)).2]
  exact Nat.add_le_add_left (grid_bound t _ _ _ m (Nat.le_refl _)) _

theorem chart_shape (t : Tape) (L n : Nat) (Z : Test) :
    (tabulate t Z L n).size=n ∧
      ∀ i, ∀ h : i<(tabulate t Z L n).size, (tabulate t Z L n)[i].size=L+1 := by
  refine ⟨rows_size _ _ _ _,?_⟩
  induction n with
  | zero => intro i h;rw [rows_size] at h;omega
  | succ n ih =>
    intro i h
    simp only [tabulate,Array.getElem_push]
    split
    next a => exact ih _ a
    next _ => exact row_size _ _ _ _ _

end Morgan.Chart.Work
