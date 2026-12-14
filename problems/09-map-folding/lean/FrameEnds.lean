import FrameLayout

/-! Locations at the two physical ends of a pass. -/
namespace ThreeRows.Frames
open Lift Transmission Shape

def outerSlot (f : Program) (right : Bool) := if right then spot f f.K else 0
def outerGuard (f : Program) (right : Bool) := if right then f.K else 0

theorem end_slots (f : Program) (right : Bool) :
    spot f (outerGuard f right) = outerSlot f right ∧
    spot f (outerGuard f right+1) = outerSlot f right+1 := by
  cases right
  · exact ⟨spot_first f, spot_second f⟩
  · exact ⟨rfl,(spot_end f).trans (spot_before f).symm⟩

theorem outer_bound (f : Program) (right : Bool) : outerSlot f right < finish f := by
  cases right
  · unfold outerSlot finish; simp
  · have e := spot_before f
    change spot f f.K < finish f
    omega

theorem outer_run (f : Program) (i : Nat) (right : Bool) :
    At f i (outerSlot f right) .G ∧ At f i (outerSlot f right+1) .g := by
  let u := outerGuard f right
  have bounds : u + 1 ≤ f.K+1 := by unfold u outerGuard; split <;> omega
  have hu : oddAt u = false := by
    unfold u outerGuard
    split <;> simp [oddAt,Program.K] <;> omega
  have hv : oddAt (u+1) = true := by
    unfold u outerGuard
    split <;> simp [oddAt,Program.K] <;> omega
  have p := guardAt i (s := u) (show u ≤ f.K+1 by omega)
  have q := guardAt i bounds
  rw [hu] at p
  rw [hv] at q
  exact ⟨(end_slots f right).1 ▸ p,(end_slots f right).2 ▸ q⟩

theorem end_G (f : Program) (w : Stack) (i : Nat) (right : Bool) (x : Nat) :
    reading f w (outerGuard f right) i x = w ⟨outerSlot f right,i,x⟩ := by
  have e : style f (outerSlot f right) = up := (outer_run f i right).1.2
  simp only [reading,sensor,(end_slots f right).1,e]
  rfl

theorem end_g (f : Program) (w : Stack) (i : Nat) (right : Bool) (x : Nat) :
    reading f w (outerGuard f right+1) i x = w ⟨outerSlot f right+1,i,reflectCell x⟩ := by
  have e : style f (outerSlot f right+1) = down := (outer_run f i right).2.2
  simp only [reading,sensor,(end_slots f right).2,e]
  rfl

variable {f : Program} {i : Nat} {w : Stack}

private theorem end_placements (hi : i+1 < f.p) (right : Bool)
    (e : (i%2 == 1) = !right) (r : Nat) (hr : r < 3) :
    Hinge f (shift (outerSlot f right) (two (f.src i) (f.dst i)) (endPoint right (endLow right r) r))
      (shift (outerSlot f right) (two (f.src i) (f.dst i)) (endPoint right (endHigh right r) r)) 1 := by
  have t := Hinge.turn (f := f) hi hr
  unfold lowPass highPass at t
  rw [e] at t
  have par : r%2 = 0 ∨ r%2 = 1 := by omega
  cases right
  · rcases par with h|h <;>
      simp [endPoint,endLow,endHigh,shift,outerSlot,two,h,endCell,mirrorRow,F,
        widthAt,actual,first,Nat.mul_comm 7] at t ⊢ <;> exact t
  · rcases par with h|h <;>
      simp [endPoint,endLow,endHigh,shift,outerSlot,two,h,endCell,mirrorRow,B,
        widthAt,actual,last,spot_before,Nat.mul_comm 7] at t ⊢ <;> exact t

private theorem map_if (g : Stack) (d : Bool) (a b : Row) :
    (if d then a else b).map g = if d then a.map g else b.map g := by cases d <;> rfl

private theorem observe_tip (verified : Verified) (ok : Valid f w) (hi : i+1 < f.p)
    (right : Bool) (e : (i%2 == 1) = !right) :
    let x := f.src i
    let y := f.dst i
    let a := reading f w
    let s := outerGuard f right
    View (endTest right) (singles a s x y)
      [if right then record a (s+1) y x else record a s x y] := by
  let x := f.src i
  let y := f.dst i
  obtain ⟨hx,hy,hne⟩ := Transmission.ends hi
  have line (j : Nat) : Run f j (outerSlot f right) [.G,.g] :=
    ⟨(outer_run f j right).1,(outer_run f j right).2,trivial⟩
  have sit : Sits (tip right) f (outerSlot f right) (two x y) := by
    apply two_sit (x := [.G,.g]) (y := [.G,.g]) rfl rfl hx hy hne _
      (line x) (line y)
    · intro d h r hr
      change some right = some d at h
      cases h
      exact end_placements hi right e r hr
    · have := outer_bound f right
      simp only [List.length_cons,List.length_nil]
      omega
  have v := Frame.shows.view (verified.tip right) sit ok
  have s0 : 0 < (tip right).span := by exact (show 0 < 2 by decide)
  have s1 : 1 < (tip right).span := by exact (show 1 < 2 by decide)
  have a0 : 0 < (tip right).arms.length := by exact (show 0 < 2 by decide)
  have a1 : 1 < (tip right).arms.length := by exact (show 1 < 2 by decide)
  have base := (end_slots f right).1
  have next := (end_slots f right).2
  simp only [Frame.singles,List.map_nil,List.map_cons,sit.single w s0 a0,
    sit.single w s1 a0,sit.single w s0 a1,sit.single w s1 a1,
    map_if,sit.weave w s1 a1 a0,sit.weave w s0 a0 a1,Nat.add_zero] at v
  dsimp only [singles,record,reading]
  rw [base,next]
  exact v

theorem anchors (verified : Verified) (ok : Valid f w) (hi : i+1 < f.p) :
    Anchor f (reading f w) i := by
  unfold Anchor
  dsimp only
  split
  · exact observe_tip verified ok hi true (by simp_all)
  · exact observe_tip verified ok hi false (by simp; omega)

end ThreeRows.Frames
