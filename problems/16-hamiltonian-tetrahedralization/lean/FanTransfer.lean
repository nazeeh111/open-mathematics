import Std

/-!
The word transfer for the loss of a second cone in fan-insertion.tex.
The finite check compares oriented triangle boundaries, independently
of any sizes. The unbounded recursion counts the accepted strings.
The interpretation of words in the given geometric region, including
the signs and the geometric restriction on column i-1, is in the paper.
-/
namespace FanTransfer
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

abbrev Word := Fin 4
abbrev Stage := Fin 3
abbrev Mask := Fin 16
abbrev Faces := Int × Int × Int × Int
abbrev Sides := Int × Int × Int × Int × Int × Int

def o : Word := 0
def p : Word := 1
def n : Word := 2
def b : Word := 3
def early : Stage := 0
def middle : Stage := 1
def terminal : Stage := 2

-- Ordered edges aN, ap, ac, Np, Nc, pc.
def word (w : Word) : Sides :=
  if w = o then (0,0,1,0,0,0) else if w = p then (0,1,0,0,0,1)
  else if w = n then (1,0,0,0,1,0) else (1,0,0,1,0,1)

def minus (u v : Sides) : Sides :=
  let (a,b,c,d,e,f) := u
  let (g,h,i,j,k,l) := v
  (a-g,b-h,c-i,d-j,e-k,f-l)

-- Signed faces in omitted-hub order a,N,p,c.
def bd (x : Faces) : Sides :=
  let (a,n,p,c) := x
  (p-c,c-n,n-p,a-c,p-a,a-n)

def plus (u v : Faces) : Faces :=
  let (a,b,c,d) := u
  let (w,x,y,z) := v
  (a+w,b+x,c+y,d+z)

def entry (q : Mask) (k : Nat) : Int :=
  if q.val &&& k == 0 then 0 else 1

def signedFaces (j : Stage) (q : Mask) : Faces :=
  let u := if j = terminal then (1:Int) else -1
  let v := if j = early then (1:Int) else -1
  (u*entry q 1, -u*entry q 2, v*entry q 4, -v*entry q 8)

/-- The boundary sum of all chosen hub faces telescopes. -/
theorem step (u v : Faces) (x y z : Sides)
    (hu : bd u = minus y x) (hv : bd v = minus z y) :
    bd (plus u v) = minus z x := by
  rcases u with ⟨_,_,_,_⟩
  rcases v with ⟨_,_,_,_⟩
  rcases x with ⟨_,_,_,_,_,_⟩
  rcases y with ⟨_,_,_,_,_,_⟩
  rcases z with ⟨_,_,_,_,_,_⟩
  simp [bd,plus,minus] at *
  omega

/-- At equal end words it suffices to test the a coefficient. -/
theorem balance (u : Faces) (x : Sides) (h : bd u = minus x x) :
    u = (u.1,u.1,u.1,u.1) := by
  rcases u with ⟨_,_,_,_⟩
  rcases x with ⟨_,_,_,_,_,_⟩
  simp [bd,minus] at *
  omega

def table (j : Stage) (u v : Word) : List Mask :=
  if j = terminal ∧ v ≠ p then [] else
  if u = v then [0] else
  if u = p ∧ v = o then [2] else
  if j = early then
    if u = o ∧ v = n then [4] else
    if u = p ∧ v = n then [6,9] else
    if u = p ∧ v = b then [8] else
    if u = b ∧ v = n then [1] else []
  else if j = middle then
    if u = n ∧ v = o then [4] else
    if u = b ∧ v = o then [5,10] else
    if u = b ∧ v = p then [8] else
    if u = b ∧ v = n then [1] else []
  else
    if u = o then [2] else if u = n then [6,9] else if u = b then [8] else []

theorem transitions : ∀ (j : Stage) (u v : Word),
    (table j u v).Nodup ∧ ∀ q : Mask,
    (q ∈ table j u v ↔ (j ≠ terminal ∨ v = p) ∧
      bd (signedFaces j q) = minus (word v) (word u)) := by
  decide +kernel


/-- A trace records the sign range, next word and subset used at each step. -/
abbrev Trace := List (Stage × Word × Mask)

def follows (u : Word) : Trace → Word → Prop
  | [], w => u = w
  | (j,v,q) :: rest, w => q ∈ table j u v ∧ follows v rest w

def total : Trace → Faces
  | [] => (0,0,0,0)
  | (j,_,q) :: rest => plus (signedFaces j q) (total rest)

theorem telescope {u w : Word} {t : Trace} (h : follows u t w) :
    bd (total t) = minus (word w) (word u) := by
  induction t generalizing u with
  | nil =>
    simp only [follows] at h
    subst w
    simp [total, bd, minus]
  | cons e rest ih =>
    obtain ⟨j,v,q⟩ := e
    rw [follows] at h
    exact step _ _ _ _ _ (((transitions j u v).2 q |>.mp h.1).2) (ih h.2)

/-- Equation (10) for every closed trace, including its first coefficient. -/
theorem closedTrace {u : Word} {t : Trace} (h : follows u t u) (d : Int) :
    total t = (-d,-d,-d,-d) ↔ (total t).1 = -d := by
  constructor
  · intro e
    rw [e]
  · intro e
    exact (balance _ _ (telescope h)).trans (by rw [e])

theorem before : ∀ u v : Word, (v = o ∨ v = p) → table early u v ≠ [] →
    (u = o ∨ u = p) ∧ ∀ q ∈ table early u v, (signedFaces early q).1 = 0 := by
  decide +kernel

/-- h equals minus the a coefficient so far. Sum once per legal subset. -/
def weight (j : Stage) (u v : Word) (h : Int) (f : Int → Nat) : Nat :=
  ((table j u v).map (fun q => f (h - (signedFaces j q).1))).sum

def ways : Nat → Word → Int → Nat
  | 0, u, h => weight terminal u p h (fun k => if k = 0 ∨ k = 1 then 1 else 0)
  | t+1, u, h =>
    weight middle u o h (ways t o) + weight middle u p h (ways t p) +
    weight middle u n h (ways t n) + weight middle u b h (ways t b)

private theorem recurrences (t : Nat) :
    ways (t+1) o 0 = ways t o 0 ∧
    ways (t+1) o 1 = ways t o 1 ∧
    ways (t+1) p 0 = ways t o 0 + ways t p 0 ∧
    ways (t+1) n 0 = ways t o 0 + ways t n 0 ∧
    ways (t+1) n 1 = ways t o 1 + ways t n 1 ∧
    ways (t+1) b 0 = ways t o 1 + ways t o 0 + ways t p 0 + ways t n 1 + ways t b 0 :=
  by
    simp (config := {decide := true}) [ways, weight, table, early, middle, terminal,
      signedFaces, entry, o, p, n, b]

theorem tail (t : Nat) :
    ways t o 0 = 1 ∧ ways t o 1 = 1 ∧ ways t p 0 = t+1 ∧
    ways t n 0 = t+1 ∧ ways t n 1 = t+2 ∧ ways t b 0 = t*t+4*t+1 := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    have h := recurrences t
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

/-- Force N or B in column i. Earlier columns can only be O or P
since column i-1 is one of those words and 'before' applies. -/
def count : Nat → Nat → Word → Nat
  | 0, t, u => weight early u n 0 (ways t n) + weight early u b 0 (ways t b)
  | k+1, t, u =>
    (table early u o).length * count k t o + (table early u p).length * count k t p

private theorem initial (t : Nat) :
    count 0 t o = ways t n 0 ∧ count 0 t p = ways t n 0 + ways t n 1 + ways t b 0 :=
  by
    simp (config := {decide := true}) [count, weight, table, early, middle, terminal,
      signedFaces, entry, o, p, n, b]

private theorem addFirst (i t : Nat) :
    count (i+1) t o = count i t o ∧ count (i+1) t p = count i t o + count i t p := by
  have a : (table early o o).length = 1 := by decide
  have b : (table early o p).length = 0 := by decide
  have c : (table early p o).length = 1 := by decide
  have d : (table early p p).length = 1 := by decide
  simp [count,a,b,c,d]

/-- Here m = i+t+1. This is the second-cone count plus one. -/
theorem secondCone (i t : Nat) :
    count i t o = t+1 ∧ count i t p + 1 = (i+t+1+4)*(t+1) := by
  induction i with
  | zero =>
    have h := initial t
    have k := tail t
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
    omega
  | succ i ih =>
    have h := addFirst i t
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at *
    omega


/-- Sum the second-cone counts for even indices 2 through m-2.
Writing m = 2*k+2, the t arguments are 2*k-1, ..., 1. -/
def release (k : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => release k j + count (2*(k-j)) (2*j+1) p

theorem releaseCount (k j : Nat) (hj : j ≤ k) :
    release k j + j = (2*k+6)*(j*(j+1)) := by
  induction j with
  | zero => simp [release]
  | succ j ih =>
    have base := ih (by omega)
    have last := (secondCone (2*(k-j)) (2*j+1)).2
    have v : 2 * (k-j) + (2*j+1) + 1 + 4 = 2*k+6 := by omega
    rw [v] at last
    rw [release]
    have ar : (j+1)*(j+1+1) = j*(j+1) + (2*j+1+1) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
    rw [ar, Nat.mul_add]
    omega

/-- Four times the number of fillings, with the two other classes included. -/
theorem allClasses (k : Nat) :
    let m := 2*k+2
    4*(2*(m+1) + release k k) + 2*m = m*m*m + 2*m*m + 12 := by
  dsimp
  have e := releaseCount k k (Nat.le_refl _)
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc,
    Nat.mul_comm, Nat.mul_left_comm] at e ⊢
  simp only [← Nat.mul_assoc] at e ⊢
  omega

#print axioms closedTrace
#print axioms allClasses
#print axioms transitions
#print axioms balance
#print axioms secondCone
end FanTransfer
