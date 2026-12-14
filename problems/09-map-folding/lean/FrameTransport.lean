import FrameLayout

namespace ThreeRows.Frames
open Transmission Lift Shape

variable {f : Program} {w : Stack} {s i j k : Nat}

def Move (f : Program) (w : Stack) (s i j : Nat) (east : Bool) :=
  let a := reading f w
  let lo := record a s i j
  let hi := record a (s+1) j i
  View (f.query s i j east) (singles a s i j ++ [if east then lo else hi])
    [if east then hi else lo]

theorem move_on {b : Frame} {u v : Nat} {q : Test} {east : Bool}
    (proof : moveOK b q u v east) (ok : Valid f w)
    (location : Sits b f k (two i j)) (num : b.arms.length = 2)
    (hu : u < b.span) (hv : v < b.span)
    (first : k+u = spot f s) (last : k+v = spot f (s+1))
    (test : f.query s i j east = q) : Move f w s i j east := by
  have obs := Frame.shows.view proof location ok
  have a : 0 < b.arms.length := by omega
  have c : 1 < b.arms.length := by omega
  unfold Move
  rw [test]
  cases east <;>
    simp only [Frame.singles,List.map_append,List.map_cons,List.map_nil,Bool.false_eq_true,
      if_false,if_true,location.single w hu a,location.single w hv a,
      location.single w hu c,location.single w hv c,location.weave w hu a c,
      location.weave w hv c a,first,last] at obs <;> exact obs

theorem test_rows (hk : k < f.tests) (i : Nat) :
    Run f i (3*k+2) [.G,(f.tile k i).block,.g] := by
  have b : 2*k+3 ≤ f.K + 1 := by unfold Program.K; omega
  have g := guardAt (s := 2*k+2) i (show 2*k+2 ≤ f.K+1 by omega)
  have x := guardAt (s := 2*k+3) i b
  have p : spot f (2*k+2) = 3*k+2 := by unfold spot; omega
  have z : spot f (2*k+3) = 3*k+4 := by unfold spot; omega
  rw [p,show oddAt (2*k+2) = false by simp [oddAt] <;> omega] at g
  rw [z,show oddAt (2*k+3) = true by simp [oddAt] <;> omega] at x
  exact ⟨g,testAt i hk,x,trivial⟩

theorem test_view (tests : Verified) (ok : Valid f w) (hk : k < f.tests)
    (hi : i < f.p) (hj : j < f.p) (tx : f.tile k i = .x) (ty : f.tile k j = .y) :
    View comparisonTest
      [(record (reading f w) (2*k+2) j i).drop 36,
       (record (reading f w) (2*k+3) i j).take 6] [] := by
  have a := test_rows hk i
  have b := test_rows hk j
  have ne : i ≠ j := by intro e; subst j; rw [tx] at ty; contradiction
  rw [tx] at a
  rw [ty] at b
  have sit : Sits compareFrame f (3*k+2) (two i j) :=
    two_sit (x := [.G,.X,.g]) (y := [.G,.Y,.g]) rfl rfl hi hj ne
      (by simp only [List.length_cons,List.length_nil,finish]; omega)
      a b (by intro _ eq; cases eq)
  have proof := Frame.shows.view tests.test sit ok
  have first := sit.weave w (s := 0) (i := 1) (j := 0) (by decide) (by decide) (by decide)
  have last := sit.weave w (s := 2) (i := 0) (j := 1) (by decide) (by decide) (by decide)
  have p : spot f (2*k+2) = 3*k+2 := by unfold spot; omega
  have z : spot f (2*k+3) = 3*k+4 := by unfold spot; omega
  unfold record reading
  rw [p,z]
  change View comparisonTest
    [(weave (sensor f w (3*k+2+0) (two i j 1))
      (sensor f w (3*k+2+0) (two i j 0))).drop 36,
     (weave (sensor f w (3*k+2+2) (two i j 0))
      (sensor f w (3*k+2+2) (two i j 1))).take 6] []
  rw [← first,← last]
  exact proof

/-- Actual neighbors of a test, with the full guard supplying the stub. -/
theorem probe_next (hk : k < f.tests) (i : Nat) :
    Run f i (3*k+2) [.G,(f.tile k i).block,.g,.G] := by
  obtain ⟨g,p,x,_⟩ := test_rows hk i
  have h := guardAt (s := 2*k+4) i (show 2*k+4 ≤ f.K+1 by unfold Program.K; omega)
  rw [show spot f (2*k+4) = 3*k+5 by unfold spot; omega,
      show oddAt (2*k+4) = false by simp [oddAt] <;> omega] at h
  exact ⟨g,p,x,h,trivial⟩

theorem probe_prev (hk : k < f.tests) (i : Nat) :
    Run f i (3*k+1) [.g,.G,(f.tile k i).block,.g] := by
  have h := guardAt (s := 2*k+1) i (show 2*k+1 ≤ f.K+1 by unfold Program.K; omega)
  rw [show spot f (2*k+1) = 3*k+1 by unfold spot; omega,
      show oddAt (2*k+1) = true by simp [oddAt] <;> omega] at h
  exact ⟨h,test_rows hk i⟩

theorem through_test (tests : Verified) (ok : Valid f w)
    (hk : k < f.tests) (hi : i < f.p) (hj : j < f.p) (ne : i ≠ j) (east : Bool) :
    Move f w (2*k+2) i j east := by
  let u := f.tile k i
  let v := f.tile k j
  have cert := tests.probe u v
  have query : f.query (2*k+2) i j east =
      if east then eastTest u.block v.block else westTest u.block v.block := by
    have occ : 2 ≤ 2*k+2 ∧ 2*k+2 < f.K ∧ (2*k+2)%2 = 0 := by unfold Program.K; omega
    simp only [Program.query,occ,if_true,show (2*k+2-2)/2 = k by omega]
    rfl
  cases east
  · have fit : Sits (across false u v) f (3*k+1) (two i j) :=
      two_sit (x := [.g,.G,u.block,.g]) (y := [.g,.G,v.block,.g]) rfl rfl hi hj ne
        (by simp only [List.length_cons,List.length_nil,finish]; omega)
        (probe_prev hk i) (probe_prev hk j) (by intro _ eq; cases eq)
    exact move_on cert.2 ok fit rfl (show 1 < 4 by decide) (show 3 < 4 by decide)
      (by unfold spot; omega) (by unfold spot; omega) query
  · have fit : Sits (across true u v) f (3*k+2) (two i j) :=
      two_sit (x := [.G,u.block,.g,.G]) (y := [.G,v.block,.g,.G]) rfl rfl hi hj ne
        (by simp only [List.length_cons,List.length_nil,finish]; omega)
        (probe_next hk i) (probe_next hk j) (by intro _ eq; cases eq)
    exact move_on cert.1 ok fit rfl (show 0 < 4 by decide) (show 2 < 4 by decide)
      (by unfold spot; omega) (by unfold spot; omega) query

end ThreeRows.Frames
