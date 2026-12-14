import LaurentBits

/-! The fixed transition and closure certificate in the paper.
The first formal variable is T. The second is the independent X.
We compare each matrix on all sixteen unit columns. -/
namespace Gap
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

abbrev Four := Bin × Bin × Bin × Bin
abbrev Column := Four × Four × Four × Four

def unit : Bin := [(0,0)]

def total (x y : Four) : Four :=
  (add x.1 y.1, add x.2.1 y.2.1, add x.2.2.1 y.2.2.1, add x.2.2.2 y.2.2.2)

infixl:65 " ⊹ " => total

def forward (x : Four) : Four := (shift (1,0) x.2.2.2,x.1,x.2.1,x.2.2.1)
def backward (x : Four) : Four := (x.2.1,x.2.2.1,x.2.2.2,shift (-1,0) x.1)
def K (x : Four) : Four := forward x ⊹ backward x
def H (x : Four) : Four := x ⊹ K x
def proj (s : Nat) (r : Bool) (x : Four) : Four :=
  match s with
  | 0 => (x.1,x.2.1,[],[])
  | 1 => ([],[],x.2.2.1,x.2.2.2)
  | _ => if r then (x.1,[],x.2.2.1,x.2.2.2) else (x.1,x.2.1,x.2.2.1,[])

def states (s : Nat) (x : Column) : Column × Column :=
  let (p,q,a,b) := x
  let u := proj s false (p ⊹ H q)
  let v := proj s true (q ⊹ H p)
  let dp := K (K p)
  let dq := K (K q)
  let pp := u ⊹ H v ⊹ K p ⊹ H q ⊹ a
  let qm := H u ⊹ v ⊹ K q ⊹ H p ⊹ dq ⊹ b
  ((p,qm,a,b),(pp,q,a ⊹ dp,b ⊹ dq))

def data (x : Four) := [x.1,x.2.1,x.2.2.1,x.2.2.2]
def column (x : Column) :=
  data x.1 ++ data x.2.1 ++ data x.2.2.1 ++ data x.2.2.2

def back (x : Column) : Column :=
  (backward x.1,backward x.2.1,backward x.2.2.1,backward x.2.2.2)

def entry : Nat → Bin
 | 0 => []
 | 1 => unit
 | 2 => [(1,0)]
 | 3 => [(0,0),(1,0)]
 | _ => [(2,0)]

def dotAux : List Nat → List Bin → Bin
 | i::l, v::r => add (mul (entry i) v) (dotAux l r)
 | _, _ => []

def dot (row : List Nat) (x : Column) := dotAux row (column x)

structure Row where
  first : List Nat
  second : List Nat
  speed : Int

def table : List Row := [
  ⟨[0,1,0,2,1,0,2,0,0,0,0,0,0,0,0,0], [0,1,0,2,1,0,2,0,0,1,0,2,1,0,2,0], 0⟩,
  ⟨[2,0,2,0,0,2,0,2,0,0,0,0,0,0,0,0], [2,0,2,0,0,2,0,2,2,0,2,0,0,2,0,2], 0⟩,
  ⟨[1,1,2,2,0,0,0,0,1,0,2,0,0,0,0,0], [1,1,2,2,0,0,0,0,0,1,0,2,0,0,0,0], 0⟩,
  ⟨[2,2,2,2,0,0,0,0,0,2,0,2,0,0,0,0], [2,2,2,2,0,0,0,0,2,0,2,0,0,0,0,0], 0⟩,
  ⟨[0,2,2,0,2,2,0,0,0,2,0,0,2,0,0,0], [0,2,2,0,2,2,0,0,0,0,2,0,0,2,0,0], 0⟩,
  ⟨[2,0,0,4,2,2,0,0,2,0,0,0,0,2,0,0], [2,0,0,4,2,2,0,0,0,0,0,4,2,0,0,0], 0⟩,
  ⟨[2,3,0,2,1,2,0,0,0,2,0,0,0,0,2,0], [2,3,0,2,1,2,0,0,2,1,0,2,1,2,2,0], 0⟩,
  ⟨[3,1,2,0,1,2,0,0,1,0,0,0,0,0,0,2], [3,1,2,0,1,2,0,0,2,1,2,0,1,2,0,2], 0⟩,
  ⟨[2,0,4,0,2,0,2,0,2,0,0,0,2,0,0,0], [4,0,4,0,2,0,4,0,0,0,4,0,0,0,4,0], 1⟩,
  ⟨[0,2,0,2,0,1,0,2,0,0,0,2,0,0,0,2], [0,2,0,4,0,2,0,2,0,2,0,0,0,2,0,0], 1⟩,
  ⟨[0,2,0,2,0,2,0,4,0,2,0,0,0,2,0,0], [0,1,0,2,0,2,0,2,0,0,0,2,0,0,0,2], -1⟩,
  ⟨[1,0,2,0,2,0,2,0,0,0,2,0,0,0,2,0], [1,0,1,0,1,0,2,0,1,0,0,0,1,0,0,0], -1⟩]

def weights : List Bin :=
  let t : Bin := [(1,0)]
  let x : Bin := [(0,1)]
  let y : Bin := [(0,2)]
  let m : Bin := [(0,0),(1,0)]
  let n : Bin := [(0,0),(2,0)]
  let p := add unit (mul t y)
  let q := add unit (shift (2,0) y)
  let r := add unit (shift (3,0) y)
  let first := mul (shift (3,0) y) (add unit y)
  [mul (mul (add n t) y) m,mul (shift (2,0) y) m,first,p,
   mul (shift (2,0) y) p,mul y q,add first (mul y m),mul (mul y t) q,
   mul (mul x t) p,mul t p,mul y r,mul x r]

def bit (n i : Nat) := if n=i then unit else []
def group (n i : Nat) : Four := (bit n i,bit n (i+1),bit n (i+2),bit n (i+3))
def basis (n : Nat) : Column := (group n 0,group n 4,group n 8,group n 12)

def follows (x : Column) (r : Row) : Bool :=
  let e := states 0 x
  let o := states 1 x
  (add (dot r.first e.2) (dot r.second e.1)).isEmpty &&
  (add (dot r.second o.2) (shift (r.speed,0) (dot r.first o.1))).isEmpty

def accumulate (a b : Column) : List Row → List Bin → Bin
  | r::rs, c::cs =>
    let s := add (dot r.first a) (shift (0,r.speed) (dot r.first b))
    add (mul c s) (accumulate a b rs cs)
  | _,_ => []

def closure (x : Column) : Bin :=
  let v := states 2 x
  accumulate (back v.1) v.2 table weights

def target (x : Column) : Bin :=
  mul [(1,0),(2,0),(3,4),(4,4)] ((x.1 ⊹ H x.2.1).2.2.2)

def valid (n : Nat) : Bool :=
  let x := basis n
  table.all (follows x) && (add (closure x) (target x)).isEmpty

theorem sizes :
    table.length=12 ∧ weights.length=12 ∧
    (table.all fun r => r.first.length==16 && r.second.length==16 &&
       r.first.all (·≤4) && r.second.all (·≤4))=true := by decide +kernel

theorem table_check : (List.range 16).all valid = true := by decide +kernel

theorem cell (j : Nat) (hj : j<16) : valid j=true :=
  List.all_eq_true.mp table_check j (List.mem_range.mpr hj)

section
variable {S : Type*} [CommRing S]

theorem transitions (char : (2:S)=0) (t x : Sˣ) (j : Nat) (hj : j<16)
    (row : Row) (hr : row ∈ table) :
    let e := states 0 (basis j)
    let o := states 1 (basis j)
    eval t x (dot row.first e.2)=eval t x (dot row.second e.1) ∧
    eval t x (dot row.second o.2)=term t x (row.speed,0)*eval t x (dot row.first o.1) := by
  have checked:=cell j hj
  simp only [valid,Bool.and_eq_true,List.all_eq_true,List.isEmpty_iff] at checked
  have ok:=checked.1 row hr
  simp only [follows,Bool.and_eq_true,List.isEmpty_iff] at ok
  dsimp only
  constructor
  · exact check_zero char _ _ _ _ ok.1
  · rw [←value_shift]
    exact check_zero char _ _ _ _ ok.2

theorem closed (char : (2:S)=0) (t x : Sˣ) (j : Nat) (hj : j<16) :
    eval t x (closure (basis j))=eval t x (target (basis j)) := by
  have checked:=cell j hj
  simp only [valid,Bool.and_eq_true,List.isEmpty_iff] at checked
  exact check_zero char _ _ _ _ checked.2

end
#print axioms table_check
#print axioms transitions
#print axioms closed
end Gap
