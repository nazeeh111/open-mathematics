import StrandIncrement

/-! Numerical driver. A CRT row starts with 2. A pass row starts with 1
    for left or 0 for right, followed by l, n, p, m, w and one
    (residue, left length, right length) triple per comparison in loop order. -/

open PalletLoading.Strands

def readBit (n : ℕ) (lo hi : Table) (i j k : ℕ) : Bool :=
  decide ((0 < lo i j ∧ 0 < hi i j) ∨ k < lo i j ∨ n - k < hi i j)

theorem readBit_iff (n : ℕ) (lo hi : Table) (i j k : ℕ) :
    readBit n lo hi i j k = true ↔ before n lo hi i j k := by
  simp [readBit, before, visible]

def replay (v : Array ℤ) : List ℤ := Id.run do
  if v[0]! = 2 then return [crt v[1]! v[2]! v[3]! v[4]! v[5]!]
  let fw := v[0]! = 1
  let l := v[1]!
  let n := v[2]!.toNat
  let p := v[3]!
  let m := v[4]!.toNat
  let w := v[5]!.toNat
  let atCell := fun i j => 6 + 3 * (i*w+j)
  let c : Calendar := fun i j =>
    let r := v[atCell i j]!
    if r < 0 then none else some r
  let t : Table := fun i j => v[atCell i j + 1]!.toNat
  let u : Table := fun i j => v[atCell i j + 2]!.toNat
  let ks := if n ≤ 24 then List.range (n+1) else [0, n/2, n]
  let rows := (List.range m).flatMap fun i => (List.range w).flatMap fun j =>
    let lf := if fw then forward n p l c t i j else mark n (backward n p l c u) t i j
    let rt := if fw then mark n (forward n p l c t) u i j else backward n p l c u i j
    let flags : List ℤ := ks.map fun k =>
      if readBit n (fun _ _ => lf) (fun _ _ => rt) i j k then 1 else 0
    (lf : ℤ) :: (rt : ℤ) :: flags
  return 1 :: rows

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let nums ← (row.trim.splitOn " ").mapM fun s =>
      match s.toInt? with
      | some v => pure v
      | none => throw (IO.userError "invalid integer")
    IO.println (String.intercalate " " ((replay nums.toArray).map toString))
