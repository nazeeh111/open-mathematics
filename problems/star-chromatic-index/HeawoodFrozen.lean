import Lean

namespace HeawoodFrozen

def left (e : Nat) := e / 3
def right (e : Nat) := 7 + (left e + [0,1,3].getD (e%3) 0)%7
def color (e : Nat) := (left e + [0,3,2].getD (e%3) 0)%7
def incident (e f : Nat) := left e == left f || right e == right f
def arcs (v : Nat) := (List.range 21).filterMap fun e =>
  if left e == v then some (e,right e) else if right e == v then some (e,left e) else none

def proper := (List.range 21).all fun e => (List.range 21).all fun f =>
  e == f || !incident e f || color e != color f

def star := (List.range 14).all fun a => (arcs a).all fun (i,b) =>
  (arcs b).all fun (j,c) => (arcs c).all fun (k,d) =>
    (arcs d).all fun (l,e) =>
      !(decide [a,b,c,d].Nodup && ![b,c,d].contains e) ||
        color i != color k || color j != color l

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem initial_valid : proper = true ∧ star = true := by decide +kernel

/-- Two edges witness an incidence conflict; four name a simple path or square. -/
def obstructs (e t : Nat) (ids : List Nat) : Bool := Id.run do
  if !(ids.contains e && ids.all (fun i => i < 21 && (i == e || color i != color e))) then return false
  let col := fun i => if i == e then t else color i
  match ids with
  | [a,b] => return a != b && incident a b && col a == col b
  | [a,b,c,d] =>
    let walk := fun x y z w v =>
      decide [x,y,z,w].Nodup && ![y,z,w].contains v
    let path := (right a == right b && left b == left c && right c == right d &&
        walk (left a) (right a) (left b) (right c) (left d)) ||
      (left a == left b && right b == right c && left c == left d &&
        walk (right a) (left a) (right b) (left c) (right d))
    return path && col a == col c && col b == col d
  | _ => return false

def witnesses : List (List (List Nat)) := [
[[], [0, 19, 20, 6], [2, 0], [1, 0], [0, 14, 12, 10], [7, 2, 0, 19], [14, 0]] ,
[[1, 0], [3, 1], [2, 1], [], [1, 3, 4, 20], [1, 17, 15, 13], [14, 0, 1, 17]] ,
[[2, 0], [3, 1, 2, 9], [], [2, 1], [2, 7, 8, 15], [7, 2], [2, 9, 10, 5]] ,
[[17, 3], [], [3, 1, 2, 9], [3, 1], [4, 3], [3, 17, 15, 13], [1, 3, 5, 10]] ,
[[17, 3, 4, 20], [4, 3], [6, 4], [5, 4], [], [2, 7, 6, 4], [4, 20, 18, 16]] ,
[[5, 12, 13, 8], [5, 3], [6, 4, 5, 12], [], [5, 4], [5, 10, 11, 18], [10, 5]] ,
[[4, 6, 8, 13], [20, 6], [], [6, 4, 5, 12], [6, 4], [7, 6], [6, 20, 18, 16]] ,
[[7, 2, 0, 19], [2, 7, 6, 20], [7, 2], [9, 7], [8, 7], [], [5, 10, 9, 7]] ,
[[13, 8], [8, 15, 16, 11], [8, 6], [9, 7, 8, 15], [], [8, 7], [0, 14, 13, 8]] ,
[[9, 2, 0, 19], [7, 9, 11, 16], [9, 2], [], [9, 7, 8, 15], [9, 7], [10, 9]] ,
[[8, 13, 12, 10], [1, 3, 5, 10], [2, 9, 10, 5], [10, 5], [12, 10], [11, 10], []] ,
[[3, 17, 16, 11], [16, 11], [11, 18, 19, 14], [11, 9], [12, 10, 11, 18], [], [11, 10]] ,
[[13, 12], [1, 3, 5, 12], [10, 12, 14, 19], [12, 5], [], [12, 10, 11, 18], [12, 10]] ,
[[], [11, 16, 15, 13], [4, 6, 8, 13], [5, 12, 13, 8], [13, 8], [15, 13], [14, 13]] ,
[[14, 0], [6, 20, 19, 14], [19, 14], [14, 0, 1, 17], [14, 12], [0, 14, 13, 15], []] ,
[[15, 13], [16, 15], [4, 6, 8, 15], [1, 17, 15, 13], [15, 8], [], [0, 14, 13, 15]] ,
[[17, 16], [], [14, 19, 18, 16], [7, 9, 11, 16], [8, 15, 16, 11], [16, 11], [18, 16]] ,
[[], [17, 3], [9, 2, 1, 17], [17, 1], [17, 3, 4, 20], [17, 15], [3, 17, 16, 18]] ,
[[3, 17, 16, 18], [18, 16], [19, 18], [7, 9, 11, 18], [4, 20, 18, 16], [18, 11], []] ,
[[19, 0], [20, 19], [], [17, 1, 0, 19], [10, 12, 14, 19], [11, 18, 19, 14], [19, 14]] ,
[[0, 19, 20, 6], [], [20, 6], [12, 5, 4, 20], [20, 4], [2, 7, 6, 20], [20, 18]] ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frozen : ∀ (e : Fin 21) (t : Fin 7), t.val ≠ color e.val →
    obstructs e t ((witnesses.getD e []).getD t []) = true := by decide +kernel

end HeawoodFrozen
