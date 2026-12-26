import Monotone.Extremes

/-! Truth tables have a bit for each of the 64 control words.
A route chooses a column at each test. The verifier propagates
the surviving input mask and requires a constant table at each stop. -/
namespace CubeTree.Six

def full : Nat := 0xffffffffffffffff

def columns : List Nat :=
  [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

def low (m j : Nat) : Nat := m &&& (full ^^^ j)
def high (m j : Nat) : Nat := m &&& j

def mono (f m : Nat) : Bool := (f &&& m == m) || (f &&& m == 0)

inductive Strategy (f : Nat) : Nat → Nat → Prop where
  | leaf {d m : Nat} : mono f m = true → Strategy f d m
  | split {d m j : Nat} : j ∈ columns →
      Strategy f d (low m j) → Strategy f d (high m j) → Strategy f (d+1) m

inductive Route where
  | stop
  | ask (i : Nat) (l r : Route)

def check (f : Nat) : Route → Nat → Nat → Bool
  | .stop, _, m => mono f m
  | .ask _ _ _, 0, _ => false
  | .ask i l r, d+1, m =>
      let j := columns[i]?.getD 0
      columns.contains j && check f l d (low m j) && check f r d (high m j)

theorem sound (f : Nat) (p : Route) (d m : Nat) (ok : check f p d m = true) :
    Strategy f d m := by
  induction p generalizing d m with
  | stop => exact .leaf ok
  | ask i l r ih jk =>
    cases d with
    | zero => simp [check] at ok
    | succ d =>
      simp only [check, Bool.and_eq_true, List.contains_iff] at ok
      exact .split ok.1.1 (ih d _ ok.1.2) (jk d _ ok.2)

def controls : List Nat :=
  [0xfeeaeee0fec00000,0xfffffff0fefe0000,0xfeeaeeeafec08080,0xfffffffafefe8080]

def certificates : List Route :=
  [(.ask 3 (.ask 2 (.ask 0 .stop (.ask 4 .stop (.ask 5 .stop .stop))) (.ask 1 (.ask 0 .stop (.ask 5 .stop .stop)) (.ask 4 (.ask 5 .stop .stop) .stop))) (.ask 4 (.ask 5 .stop (.ask 0 (.ask 1 .stop .stop) .stop)) (.ask 0 (.ask 1 (.ask 2 .stop .stop) .stop) .stop))),
   (.ask 4 (.ask 5 .stop (.ask 2 (.ask 3 .stop .stop) .stop)) (.ask 0 (.ask 1 (.ask 2 (.ask 5 .stop .stop) .stop) .stop) .stop)),
   (.ask 1 (.ask 0 (.ask 2 .stop (.ask 3 .stop (.ask 4 .stop .stop))) (.ask 5 (.ask 3 .stop (.ask 4 .stop .stop)) .stop)) (.ask 2 (.ask 3 (.ask 0 .stop (.ask 5 .stop .stop)) (.ask 4 (.ask 5 .stop .stop) .stop)) (.ask 0 (.ask 4 (.ask 5 .stop .stop) .stop) .stop))),
   (.ask 0 (.ask 4 (.ask 5 .stop (.ask 2 (.ask 3 .stop .stop) .stop)) (.ask 1 (.ask 2 (.ask 5 .stop .stop) .stop) .stop)) (.ask 4 (.ask 5 (.ask 1 .stop (.ask 2 .stop .stop)) .stop) .stop))]

theorem meet_join :
    0xfeeaeee0fec00000 = ((0xfffffff0fefe0000 : Nat) &&& 0xfeeaeeeafec08080) ∧
    0xfffffffafefe8080 = ((0xfffffff0fefe0000 : Nat) ||| 0xfeeaeeeafec08080) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem verified :
    (controls.zip certificates).map (fun p => check p.1 p.2 5 full) =
      [true,true,true,true] := by decide +kernel

theorem five (t : Nat) (h : t ∈ controls) : Strategy t 5 full := by
  have a : ∀ p ∈ controls.zip certificates, check p.1 p.2 5 full = true := by
    intro p hp
    have m := List.mem_map_of_mem (f:=fun v : Nat × Route => check v.1 v.2 5 full) hp
    rw [verified] at m
    simpa using m
  have m : t ∈ (controls.zip certificates).map Prod.fst := by
    rw [show (controls.zip certificates).map Prod.fst = controls from rfl]
    exact h
  obtain ⟨p,hp,e⟩ := List.mem_map.mp m
  subst t
  exact sound _ _ _ _ (a p hp)

def population : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => (x % 2) + population k (x >>> 1)

def counts (t : Nat) : List Nat := columns.map fun j => population 64 (low t j)

set_option maxHeartbeats 1200000 in
theorem faces : controls.map counts =
    [[11,11,11,10,9,9],[20,20,18,19,12,14],
     [11,12,13,13,13,11],[20,21,20,22,16,16]] := by decide +kernel

def depends (f : Nat) : Bool :=
  (List.range 6).all fun j =>
    ((f ^^^ (f >>> (2^j))) &&& (full ^^^ (columns[j]?.getD 0))) != 0

theorem support : controls.map depends = [true,true,true,true] := by decide +kernel

end CubeTree.Six
