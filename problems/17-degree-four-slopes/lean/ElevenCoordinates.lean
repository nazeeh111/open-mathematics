import Std

/- The replay driver supplies one line per graph: 2*n coordinate integers,
   then endpoint codes n*u+v for the graph's edges. -/
namespace DegreeFourSlopes.ElevenCoordinates

def order := (include_str "CoordinateOrder.txt").trim.toNat!
def expected := (include_str "CoordinateCount.txt").trim.toNat!

def valid (line : String) : Bool := Id.run do
  let some entries := (line.splitOn " ").mapM String.toInt? | return false
  let a := entries.toArray
  if a.size < 2*order then return false
  for i in [:order] do
    for j in [:i] do
      if a[2*i]! == a[2*j]! && a[2*i+1]! == a[2*j+1]! then return false
  for k in [2*order:a.size] do
    if a[k]! < 0 || a[k]! >= (order*order : Nat) then return false
    let u := a[k]!.toNat / order
    let v := a[k]!.toNat % order
    if u == v then return false
    let x := a[2*u]!
    let y := a[2*u+1]!
    let dx := a[2*v]! - x
    let dy := a[2*v+1]! - y
    if !(dx == 0 || dy == 0 || dy == dx || dy == 2*dx || dy == 3*dx) then return false
    for w in [:order] do
      if w != u && w != v then
        let h := a[2*w]! - x
        let z := a[2*w+1]! - y
        if h*dy == z*dx && h*(h-dx)+z*(z-dy) <= 0 then return false
  return true

def records := (include_str "ElevenInput.txt").trim.splitOn "\n"
set_option maxRecDepth 100000 in
theorem certificates : records.length = expected ∧ records.all valid = true := by native_decide

#print axioms certificates
end DegreeFourSlopes.ElevenCoordinates
