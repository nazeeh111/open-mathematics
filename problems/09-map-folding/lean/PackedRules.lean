import PackedAddress

/-! Direct evaluation formulas for the bounded expression, separated
from the machine implementation of its arithmetic. -/
namespace Morgan.Packed

def same (a b : Nat) := if a = b then 1 else 0
def less (a b : Nat) := if a < b then 1 else 0
def br (p a b : Nat) := if p = 0 then b else a

structure Row where
  guard : Nat
  link : Nat → Nat

def blank (x : Nat) : Row := ⟨x,fun _ => 0⟩
def single (x a : Nat) : Row := ⟨x,fun j => same j a⟩
def both (x a b : Nat) : Row := ⟨x,fun j => br (same j a) 1 (same j b)⟩
def select (p : Nat) (a b : Row) : Row :=
  ⟨br p a.guard b.guard,fun j => br p (a.link j) (b.link j)⟩

def Rows (C : Nat → Prop) (r : Row) :=
  r.guard = 1 ∧ ∀ j, r.link j = 1 → C j

theorem row_blank {C : Nat → Prop} {x} : Rows C (blank x) ↔ x = 1 := by
  simp [Rows,blank]

theorem row_single {C : Nat → Prop} {x a} : Rows C (single x a) ↔ x = 1 ∧ C a := by
  simp [Rows,single,same]

theorem row_both {C : Nat → Prop} {x a b} :
    Rows C (both x a b) ↔ x = 1 ∧ C a ∧ C b := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨e,h a (by simp [both,same,br]),h b (by simp [both,same,br])⟩
  rintro ⟨e,u,v⟩
  refine ⟨e,?_⟩
  intro j h
  by_cases t : j = a
  · exact t ▸ u
  have s : j = b := by simpa [both,br,same,t] using h
  exact s ▸ v

theorem select_eq (p a : Nat) (x y : Row) :
    select (same p a) x y = if p = a then x else y := by
  by_cases eq : p = a <;> simp [select,same,br,eq]

theorem same_iff (x y : Nat) : same x y = 1 ↔ x = y := by simp [same]
theorem less_iff (x y : Nat) : less x y = 1 ↔ x < y := by simp [less]
theorem times (x y : Nat) : x*y = 1 ↔ x = 1 ∧ y = 1 := by
  constructor
  · intro e
    have a : x ≠ 0 := by rintro rfl; simp at e
    have b : y ≠ 0 := by rintro rfl; simp at e
    have p := Nat.mul_le_mul_left x (show 1 ≤ y by omega)
    have q := Nat.mul_le_mul_right y (show 1 ≤ x by omega)
    rw [Nat.mul_one] at p
    rw [Nat.one_mul] at q
    omega
  rintro ⟨rfl,rfl⟩; rfl

def leaf (n i j b x : Nat) := blank (same j (i+1) * same x 2 * same b (width n))
def skip (n k i j s p x : Nat) :=
  let z := br (same i 0) (width n) (s+2*x-1)
  let test := br (same i 0) (same s (width n)) (less 0 (s+2*x) * less z (base n))
  single (less x 2 * test) (addr n k (i+1-p) (j-p) z)
def matched (n k i j b u x : Nat) :=
  single (less x 2 * same u x * same b (width n)) (addr n k (i+1) (j-1) (width n))
def infinity (n k i j p u : Nat) :=
  single (same i 1 * less u 2) (addr n k (i+p) (j-1+p) (width n))
def divide (n k i j s p z t c : Nat) :=
  let carry := br (same i 1) t s
  both (less i z * less (z+1) j * same c 3)
    (addr n k i z (br p carry (width n))) (addr n k (z+1) j (br p (width n) carry))
def top (n k i j b p z t u : Nat) :=
  both (same u 3 * same b (width n) * less i z * less z j)
    (addr n k (i+p) z t) (addr n k z (j-1+p) (2*width n-t))
def bot (n k i j b p z x : Nat) :=
  both (same x 3 * less i z * less z j)
    (addr n k (i+1-p) z (br p b (width n))) (addr n k z (j-p) (br p (width n) b))

def entry (n k i j s m z t : Nat) (dir atom : Nat → Nat) :=
  let p := dir i
  let u := atom (br p i (j-1))
  let x := atom (br p (j-1) i)
  let b := br (same i 1) (width n) s
  select (same m 0) (leaf n i j b (atom i)) <|
  select (same m 1) (skip n k i j s p x) <|
  select (same m 2) (matched n k i j b u x) <|
  select (same m 3) (infinity n k i j p u) <|
  select (same m 4) (divide n k i j s p z t (atom z)) <|
  select (same m 5) (top n k i j b p z t u) (bot n k i j b p z x)

def active (n k i j : Nat) (dir : Nat → Nat) :=
  less k (2*n) * less i j * less j (width n+1) * (1-same (dir i) (dir j))

def table (n k i j s a : Nat) (dir atom : Nat → Nat) : Row :=
  let r := entry n k i j s (a%7) (a/7%base n) (a/7/base n) dir atom
  ⟨active n k i j dir * r.guard,r.link⟩

def initial (n size a : Nat) (corner right : Nat → Nat) : Row :=
  ⟨less 0 n * same size (3*n-2) * less a (2*n) * same (corner a) 3 * right a,
    fun j => br (less 0 j * less j n) 1 (same j (addr n a 0 (width n) (width n)))⟩

def query (n size p a : Nat) (corner right localOK : Nat → Nat) :=
  let k := anchor n p
  let atom := fun x => br (less x 2) 2 (corner ((k+x-1)%(2*n)))
  let dir := fun x => br (less x 2) (1-x) (right ((k+x-2)%(2*n)))
  select (same p 0) (initial n size a corner right)
    (select (less p n) (blank (localOK (p-1)))
      (table n k (first n p) (final n p) (acc n p) a dir atom))

end Morgan.Packed
