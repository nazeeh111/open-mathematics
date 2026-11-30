import Std

namespace AffineCertificate

abbrev Matrix := Nat
abbrev Affine := Matrix × Matrix -- translation, linear part
def ident : Matrix := 65
def generator : Nat → Affine
  | 0 => (ident, ident)
  | 1 => (0, 69)
  | _ => (0, 22)

/-- Polynomial basis with α² = α+1. -/
def fm (x y : Nat) : Nat :=
  let αx := ((x <<< 1) ^^^ (if x &&& 2 == 0 then 0 else 7))
  (if y &&& 1 == 0 then 0 else x) ^^^ (if y &&& 2 == 0 then 0 else αx)
def entry (x i : Nat) : Nat := (x >>> (2*i)) &&& 3
def pack (a b c d : Nat) : Matrix := a + 4*b + 16*c + 64*d
def mm (x y : Matrix) : Matrix :=
  let e := entry x
  let f := entry y
  pack (fm (e 0) (f 0) ^^^ fm (e 1) (f 2))
       (fm (e 0) (f 1) ^^^ fm (e 1) (f 3))
       (fm (e 2) (f 0) ^^^ fm (e 3) (f 2))
       (fm (e 2) (f 1) ^^^ fm (e 3) (f 3))
def det (x : Matrix) : Nat :=
  fm (entry x 0) (entry x 3) ^^^ fm (entry x 1) (entry x 2)
def adj (x : Matrix) : Matrix := pack (entry x 3) (entry x 1) (entry x 2) (entry x 0)
def groupMul (x y : Affine) : Affine := (x.1 ^^^ mm x.2 y.1, mm x.2 y.2)
def one : Affine := (0, ident)
def subgroup : List Matrix :=
  let h := 22
  [ident,h,mm h h,mm (mm h h) h,mm (mm h h) (mm h h)]
def canonical (h : Matrix) : Matrix := subgroup.foldl (fun a k => min a (mm k h)) h

def representatives : Array Matrix :=
  ((List.range 256).filter fun h => det h == 1 && canonical h == h).toArray

structure Row where
  coeff : Nat
  linear : Matrix
  base : Matrix
  word : List Nat

def parse (line : String) : Option Row := do
  let [c, h, v, w] := line.splitOn "\t" | none
  let c ← c.toNat?
  let h ← h.toNat?
  let v ← v.toNat?
  let w ← w.toList.mapM fun ch => if ch == '0' then some 0 else
    if ch == '1' then some 1 else if ch == '2' then some 2 else none
  if c < 1 || c > 3 || h ≥ 256 || v ≥ 256 || det h != 1 || w.isEmpty then none
  else some ⟨c,h,v,w⟩

def indexOf (h : Nat) : Nat := representatives.toList.idxOf (canonical h)
def step (x j : Nat) : Nat :=
  let (a,l) := generator j
  let v := x % 256
  let h := representatives[x/256]!
  256 * indexOf (mm h l) + mm (adj l) (v ^^^ a)

def check (rows : List Row) : Except String Nat := do
  if representatives.size != 12 then throw "coset enumeration"
  let vertices := 256 * representatives.size
  let edges := 3 * vertices
  let steps := (List.range edges).toArray.map fun i => step (i/3) (i%3)
  let mut count := Array.replicate edges 0
  let mut targetWeight := 0
  for row in rows do
    let g := row.word.foldl (fun a j => groupMul a (generator j)) one
    let g2 := groupMul g g
    if groupMul g2 g2 != one then throw "word has order outside 1, 2, 4"
    if g.2 == ident && det g.1 != 0 then
      if g.1 != ident || row.word != [0] then throw "unexpected invertible translation word"
      targetWeight := targetWeight + row.coeff
    let start := 256 * indexOf row.linear + row.base
    let mut x := start
    for _ in [:4] do
      for j in row.word do
        let edge := 3*x+j
        if edge ≥ edges then throw "edge outside coset graph"
        count := count.set! edge ((count[edge]! + row.coeff) % 4)
        x := steps[edge]!
    if x != start then throw "fourth power path did not close"
  if targetWeight % 2 != 1 then throw "target coefficient has even parity"
  if !count.all (· == 0) then throw "edge relation failed"
  return rows.length

/-- Finite summation for the certificate's row-to-edge pairing. -/
def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: t => f a + total f t

private theorem total_add {α} (f g : α → Nat) (xs : List α) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [total, ih]; omega

private theorem total_zero {α} (xs : List α) : total (fun _ => 0) xs = 0 := by
  induction xs <;> simp_all [total]

private theorem total_scale {α} (f : α → Nat) (n : Nat) (xs : List α) :
    total (fun x => f x * n) xs = total f xs * n := by
  induction xs <;> simp_all [total, Nat.add_mul]

private theorem total_swap {α β} (f : α → β → Nat) (xs : List α) (ys : List β) :
    total (fun x => total (f x) ys) xs = total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp [total, total_zero]
  | cons a xs ih => simp only [total, ← total_add, ih]

private theorem total_congr_mod {α} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x % 4 = g x % 4) : total f xs % 4 = total g xs % 4 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun x hx => h x (by simp [hx]))
    simp only [total]
    omega

/-- Rows already include their certificate coefficients. No scalar cochain
can evaluate each row to twice its target weight modulo four when the
column totals vanish modulo four and the sum of target weights is odd. -/
theorem no_detecting_cochain {α β} (rows : List α) (edges : List β)
    (count : α → β → Nat) (weight : α → Nat)
    (edgeZero : ∀ e ∈ edges, total (fun r => count r e) rows % 4 = 0)
    (oddWeight : total weight rows % 2 = 1) :
    ¬ ∃ label : β → Nat, ∀ r ∈ rows,
      total (fun e => count r e * label e) edges % 4 = (weight r * 2) % 4 := by
  rintro ⟨label, h⟩
  have h₁ := total_congr_mod rows _ _ h
  rw [total_scale, total_swap] at h₁
  have hz : ∀ e ∈ edges, total (fun r => count r e * label e) rows % 4 = 0 := by
    intro e he
    rw [total_scale, Nat.mul_mod, edgeZero e he]
    simp
  have h₂ := total_congr_mod edges _ (fun _ => 0) hz
  rw [total_zero] at h₂
  omega

#print axioms no_detecting_cochain

theorem five_cycle : subgroup = [65, 22, 106, 169, 148] ∧ mm 22 148 = ident := by decide
theorem coset_count : representatives.size = 12 := by decide
/-- Conjugation by matrix 22 fixes precisely its centralizer. The first
count ranges over all additive-base indices and the second over SL₂(4). -/
theorem commuting_matrices_count :
    ((List.range 256).filter (fun a => mm 22 a == mm a 22)).length = 16 := by decide

theorem commuting_special_linear_count :
    ((List.range 256).filter (fun h => det h == 1 && mm 22 h == mm h 22)).length = 5 := by decide

#print axioms commuting_matrices_count
#print axioms commuting_special_linear_count
#print axioms coset_count

end AffineCertificate

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "pass dependence.tsv")
  let lines := (← IO.FS.readFile file).splitOn "\n"
  if lines.head? != some "coefficient\tlinear\tbase\tword" then throw (IO.userError "invalid certificate header")
  let records := lines.drop 1 |>.filter (fun s => !s.isEmpty)
  let some rows := records.mapM AffineCertificate.parse | throw (IO.userError "invalid certificate row")
  match AffineCertificate.check rows with
  | .ok n => IO.println s!"verified {n} rows, 3072 starting vertices, 9216 edge coefficients"
  | .error e => throw (IO.userError e)
