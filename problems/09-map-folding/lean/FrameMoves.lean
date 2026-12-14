import FrameTransport

/-! Covering every transition between successive guard positions. -/

namespace ThreeRows.Frames
open Lift Shape Transmission

variable {f : Program} {w : Stack} {i j k s : Nat}

private theorem extra_test (d : Letter) (flag : Bool) : ∃ u, extra flag u = d.block := by
  cases d with
  | x => exact ⟨.x,rfl⟩
  | y => exact ⟨.y,rfl⟩
  | z => exact ⟨.z,rfl⟩

theorem odd_run (i : Nat) (hk : k ≤ f.tests) :
    At f i (3*k+1) .g ∧ At f i (3*k+2) .G := by
  have h := guardAt (s := 2*k+1) i (show 2*k+1 ≤ f.K+1 by unfold Program.K; omega)
  have g := guardAt (s := 2*k+2) i (show 2*k+2 ≤ f.K+1 by unfold Program.K; omega)
  rw [show spot f (2*k+1) = 3*k+1 by unfold spot; omega,
      show oddAt (2*k+1) = true by simp [oddAt] <;> omega] at h
  rw [show spot f (2*k+2) = 3*k+2 by unfold spot; omega,
      show oddAt (2*k+2) = false by simp [oddAt] <;> omega] at g
  exact ⟨h,g⟩

theorem all_first (f : Program) (i : Nat) : Run f i 0 [.G,.g,.G] := by
  have a := guardAt (s := 0) i (show 0 ≤ f.K+1 by omega)
  have b := odd_run i (Nat.zero_le f.tests)
  rw [spot_first] at a
  exact ⟨a,b.1,b.2,trivial⟩

theorem all_last (f : Program) (i : Nat) : Run f i (3*f.tests+1) [.g,.G,.g] := by
  have a := guardAt (s := f.K+1) i (Nat.le_refl _)
  have b := odd_run i (Nat.le_refl f.tests)
  rw [spot_end, show oddAt (f.K+1) = true by simp [oddAt,Program.K] <;> omega] at a
  exact ⟨b.1,b.2,a,trivial⟩

theorem ahead (i : Nat) (hk : k ≤ f.tests) :
    ∃ u, Run f i (3*k+1) [.g,.G,extra true u] := by
  by_cases endpt : k = f.tests
  · subst k; exact ⟨.guard,all_last f i⟩
  have h := testAt (k := k) i (show k < f.tests by omega)
  obtain ⟨d,e⟩ := extra_test (f.tile k i) true
  have u := odd_run i hk
  rw [← e] at h
  exact ⟨d,u.1,u.2,h,trivial⟩

theorem behind (i : Nat) (hk : k ≤ f.tests) :
    ∃ u, Run f i (3*k) [extra false u,.g,.G] := by
  cases k with
  | zero => exact ⟨.guard,all_first f i⟩
  | succ k =>
    have h := testAt (k := k) i (show k < f.tests by omega)
    obtain ⟨d,e⟩ := extra_test (f.tile k i) false
    have u := odd_run i hk
    rw [← e,show 3*k+3 = 3*k.succ by omega] at h
    exact ⟨d,h,u.1,u.2,trivial⟩

theorem odd_moves (tests : Verified) (ok : Valid f w)
    (hk : k ≤ f.tests) (hi : i < f.p) (hj : j < f.p) (ne : i ≠ j) (east : Bool) :
    Move f w (2*k+1) i j east := by
  have q : f.query (2*k+1) i j east = if east then nextTest else prevTest := by
    have h : (2*k+1)%2 ≠ 0 := by omega
    simp [Program.query,h]
  cases east
  · obtain ⟨u,iu⟩ := behind i hk
    obtain ⟨v,jv⟩ := behind j hk
    have fits : Sits (reverse true u v) f (3*k) (two i j) :=
      two_sit (x := [extra false u,.g,.G]) (y := [extra false v,.g,.G]) rfl rfl hi hj ne
        (by simp only [List.length_cons,List.length_nil,finish]; omega) iu jv
        (by intro _ h; cases h)
    exact move_on (tests.direct true u v).2 ok fits rfl
      (show 1 < 3 by decide) (show 2 < 3 by decide)
      (by unfold spot; omega) (by unfold spot; omega) q
  · obtain ⟨u,iu⟩ := ahead i hk
    obtain ⟨v,jv⟩ := ahead j hk
    have fits : Sits (forward true u v) f (3*k+1) (two i j) :=
      two_sit (x := [.g,.G,extra true u]) (y := [.g,.G,extra true v]) rfl rfl hi hj ne
        (by simp only [List.length_cons,List.length_nil,finish]; omega) iu jv
        (by intro _ h; cases h)
    exact move_on (tests.direct true u v).1 ok fits rfl
      (show 0 < 3 by decide) (show 1 < 3 by decide)
      (by unfold spot; omega) (by unfold spot; omega) q

theorem to_right (tests : Verified) (ok : Valid f w)
    (hs : s < f.K) (hi : i < f.p) (hj : j < f.p) (ne : i ≠ j) :
    Move f w s i j true := by
  by_cases e : s = 0
  · subst s
    have fit : Sits (forward false .guard .guard) f 0 (two i j) :=
      two_sit (x := [.G,.g,.G]) (y := [.G,.g,.G]) rfl rfl hi hj ne
        (by simp only [List.length_cons,List.length_nil,finish]; omega)
        (all_first f i) (all_first f j) (by intro _ h; cases h)
    exact move_on (tests.direct false .guard .guard).1 ok fit rfl
      (by decide) (by decide) (spot_first f).symm (spot_second f).symm (by simp [Program.query])
  have step : s = 2*(s/2)+1 ∨ s = 2*((s-2)/2)+2 := by omega
  unfold Program.K at hs
  rcases step with a|a
  · exact a.symm ▸ odd_moves tests ok (k := s/2) (by omega) hi hj ne true
  · exact a.symm ▸ through_test tests ok (k := (s-2)/2) (by omega) hi hj ne true

theorem to_left (tests : Verified) (ok : Valid f w)
    (lo : 1 ≤ s) (hs : s ≤ f.K) (hi : i < f.p) (hj : j < f.p) (ne : i ≠ j) :
    Move f w s i j false := by
  by_cases e : s = f.K
  · subst s
    have fit : Sits (reverse false .guard .guard) f (3*f.tests+1) (two i j) :=
      two_sit (x := [.g,.G,.g]) (y := [.g,.G,.g]) rfl rfl hi hj ne
        (by simp only [List.length_cons,List.length_nil,finish]; omega)
        (all_last f i) (all_last f j) (by intro _ h; cases h)
    exact move_on (tests.direct false .guard .guard).2 ok fit rfl
      (by decide) (by decide) (by unfold spot Program.K; omega)
      (by unfold spot Program.K; omega) (by simp [Program.query])
  have step : s = 2*(s/2)+1 ∨ s = 2*((s-2)/2)+2 := by omega
  have gt : s < 2*f.tests+2 := by unfold Program.K at *; omega
  rcases step with a|a
  · exact a.symm ▸ odd_moves tests ok (k := s/2) (by omega) hi hj ne false
  · exact a.symm ▸ through_test tests ok (k := (s-2)/2) (by omega) hi hj ne false

end ThreeRows.Frames
