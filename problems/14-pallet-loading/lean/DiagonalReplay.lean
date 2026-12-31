import DiagonalPacket

/-! Evaluate tiles and holes for audit_diagonal_lean.py. -/
namespace PalletLoading.DiagonalPacket

private def showPositions (a b l h m : ℕ) (indices gaps : List ℕ) : IO Unit := do
  for i in indices do
    let t := tile a b l h m i
    IO.println s!"T {a} {b} {l} {h} {m} {i} {t.x} {t.y} {t.w} {t.h}"
  for r in gaps do
    let t := hole (a*l) (b*h) r
    IO.println s!"G {a} {b} {l} {h} {m} {r} {t.x} {t.y} {t.w} {t.h}"

private def small (a b l h m : ℕ) : IO Unit :=
  showPositions a b l h m (List.range (count m l h)) (List.range (m-1))

private def large (k : ℕ) : IO Unit := do
  let z := 2^k + 7
  let a := 4*z+1
  let b := 3*z+1
  let m := 2*z+1
  let n := count m 3 4
  let ix := [0, 1, 11, 12, 13, m*12-1, m*12, m*12+1, n/2, n-2, n-1]
  let gaps := [0, m/2, m-2]
  showPositions a b 3 4 m ix gaps
  showPositions b a 4 3 m ix gaps

#eval small 9 7 3 4 5
#eval small 7 9 4 3 5
#eval small 3 2 1 2 1
#eval small 3 2 1 2 9
#eval small 2 3 3 2 4
#eval small 5 3 1 3 6
#eval small 3 5 3 1 6
#eval small 2 13 1 3 8
#eval small 13 2 3 1 8
#eval large 80
#eval large 512
#eval large 2048

end PalletLoading.DiagonalPacket

