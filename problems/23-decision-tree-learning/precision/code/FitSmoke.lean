import Direct.FitFinite
open UniformBarrier
open Direct.Fit Direct.Repetition.Cut Direct.Repetition.Prune
namespace FitSmoke

def majority3 (x : Input (Fin 3)) : Bool :=
  x 0 && x 1 || x 1 && x 2 || x 2 && x 0

def isFresh {n : ℕ} : DT (Fin n) → Face (Fin n) → Bool
  | .leaf _, _ => true
  | .ask i l r, F => (F i).isNone && isFresh l (pin F i false) && isFresh r (pin F i true)

def table3 (code : ℕ) (x : Input (Fin 3)) : Bool :=
  code.testBit ((x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat)


def check (budget precision : ℕ) (f : Input (Fin 3) → Bool) :=
  let z := program budget 4 3 precision (fun x : Input (Fin 3) => x) f
  (isFresh z blank, z.leaves, depth z, dist f z.run)

#eval check 6 2 majority3
#eval check 8 1 (table3 150)

#eval
  let out := (List.range 256).map (fun code => check 8 2 (table3 code))
  out.countP (fun (fresh, l, d, e) => fresh && decide (l ≤ 8 ∧ d ≤ 3 ∧ e = 0))

end FitSmoke
