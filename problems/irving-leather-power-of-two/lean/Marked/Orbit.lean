import Std

namespace IrvingLeather.Orbits

/-- Centralizer size, number of square roots, number of fixed assignments. -/
abbrev Row := Nat × Nat × Nat

def step (m : Nat) (v : List Row) : List Row :=
  v.flatMap fun (z,r,f) =>
    (2*z^2, r^2+z, z^m*f^2) :: (if r = 0 then [] else [(2*z, 0, r^m*f)])

def rows (k : Nat) : List Row :=
  (List.range k).foldl (fun v j => step (2^(k-1-j)) v) [(1,1,1)]

/-- Check the class sizes and the undivided fixed-point sum. -/
def count (k n : Nat) : Bool :=
  let g := 2^(2^k-1)
  (rows k).all (fun (z,_,_) => 0 < z && g % z == 0) &&
  ((rows k).map fun (z,_,f) => (g / z)*f).sum == g*n

theorem smallOrbits :
    count 0 1 = true ∧ count 1 1 = true ∧ count 2 1 = true ∧
    count 3 6 = true ∧ count 4 2373632 = true ∧
    count 5 42535316147527687617898410482931335168 = true := by
  decide +kernel

theorem sizeEight :
    rows 3 = [(128,44,128),(16,0,24),(32,4,64),(128,12,128),(16,0,8)] := by
  decide +kernel

#print axioms smallOrbits
#print axioms sizeEight

end IrvingLeather.Orbits
