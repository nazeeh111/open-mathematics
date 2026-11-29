import Window17Data

namespace Tangrams.ConcreteWindow17

private def interior (a : Fin 17) : Bool :=
  (List.range 238).all (fun phase => decodeKey (key a a phase) == label a a phase)

private def seam (a b : Fin 17) : Bool :=
  (List.range' 238 18).all (fun phase => decodeKey (key a b phase) == label a b phase)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem cases17 {P : Fin 17 → Prop}
    (h0 : P 0)
    (h1 : P 1)
    (h2 : P 2)
    (h3 : P 3)
    (h4 : P 4)
    (h5 : P 5)
    (h6 : P 6)
    (h7 : P 7)
    (h8 : P 8)
    (h9 : P 9)
    (h10 : P 10)
    (h11 : P 11)
    (h12 : P 12)
    (h13 : P 13)
    (h14 : P 14)
    (h15 : P 15)
    (h16 : P 16)
    (a : Fin 17) : P a := by
  have range : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 ∨ a.val = 12 ∨ a.val = 13 ∨ a.val = 14 ∨ a.val = 15 ∨ a.val = 16 := by omega
  rcases range with h0' | h1' | h2' | h3' | h4' | h5' | h6' | h7' | h8' | h9' | h10' | h11' | h12' | h13' | h14' | h15' | h16'
  · exact (show a = 0 from Fin.ext h0').symm ▸ h0
  · exact (show a = 1 from Fin.ext h1').symm ▸ h1
  · exact (show a = 2 from Fin.ext h2').symm ▸ h2
  · exact (show a = 3 from Fin.ext h3').symm ▸ h3
  · exact (show a = 4 from Fin.ext h4').symm ▸ h4
  · exact (show a = 5 from Fin.ext h5').symm ▸ h5
  · exact (show a = 6 from Fin.ext h6').symm ▸ h6
  · exact (show a = 7 from Fin.ext h7').symm ▸ h7
  · exact (show a = 8 from Fin.ext h8').symm ▸ h8
  · exact (show a = 9 from Fin.ext h9').symm ▸ h9
  · exact (show a = 10 from Fin.ext h10').symm ▸ h10
  · exact (show a = 11 from Fin.ext h11').symm ▸ h11
  · exact (show a = 12 from Fin.ext h12').symm ▸ h12
  · exact (show a = 13 from Fin.ext h13').symm ▸ h13
  · exact (show a = 14 from Fin.ext h14').symm ▸ h14
  · exact (show a = 15 from Fin.ext h15').symm ▸ h15
  · exact (show a = 16 from Fin.ext h16').symm ▸ h16

private theorem interior_0 : interior 0 = true := by decide +kernel
private theorem interior_1 : interior 1 = true := by decide +kernel
private theorem interior_2 : interior 2 = true := by decide +kernel
private theorem interior_3 : interior 3 = true := by decide +kernel
private theorem interior_4 : interior 4 = true := by decide +kernel
private theorem interior_5 : interior 5 = true := by decide +kernel
private theorem interior_6 : interior 6 = true := by decide +kernel
private theorem interior_7 : interior 7 = true := by decide +kernel
private theorem interior_8 : interior 8 = true := by decide +kernel
private theorem interior_9 : interior 9 = true := by decide +kernel
private theorem interior_10 : interior 10 = true := by decide +kernel
private theorem interior_11 : interior 11 = true := by decide +kernel
private theorem interior_12 : interior 12 = true := by decide +kernel
private theorem interior_13 : interior 13 = true := by decide +kernel
private theorem interior_14 : interior 14 = true := by decide +kernel
private theorem interior_15 : interior 15 = true := by decide +kernel
private theorem interior_16 : interior 16 = true := by decide +kernel

private theorem interior_checked (a : Fin 17) : interior a = true :=
  cases17 (P := fun x => interior x = true)
    interior_0 interior_1 interior_2 interior_3 interior_4 interior_5 interior_6 interior_7 interior_8 interior_9 interior_10 interior_11 interior_12 interior_13 interior_14 interior_15 interior_16 a

private theorem seam_checked_0 (b : Fin 17) (h : (0 : Fin 17) ≠ b) :
    seam 0 b = true := by
  refine cases17 (P := fun x => (0 : Fin 17) ≠ x → seam 0 x = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b h
  · intro unequal; exact False.elim (unequal rfl)
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel

private theorem seam_checked_1 (b : Fin 17) (h : (1 : Fin 17) ≠ b) :
    seam 1 b = true := by
  refine cases17 (P := fun x => (1 : Fin 17) ≠ x → seam 1 x = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b h
  · intro _; decide +kernel
  · intro unequal; exact False.elim (unequal rfl)
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel

private theorem seam_checked_2 (b : Fin 17) (h : (2 : Fin 17) ≠ b) :
    seam 2 b = true := by
  refine cases17 (P := fun x => (2 : Fin 17) ≠ x → seam 2 x = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b h
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro unequal; exact False.elim (unequal rfl)
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel

private theorem seam_checked_3 (b : Fin 17) (h : (3 : Fin 17) ≠ b) :
    seam 3 b = true := by
  refine cases17 (P := fun x => (3 : Fin 17) ≠ x → seam 3 x = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b h
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro unequal; exact False.elim (unequal rfl)
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel

private theorem seam_checked_4 (b : Fin 17) (h : (4 : Fin 17) ≠ b) :
    seam 4 b = true := by
  refine cases17 (P := fun x => (4 : Fin 17) ≠ x → seam 4 x = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b h
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro unequal; exact False.elim (unequal rfl)
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel

private theorem seam_checked_5 (b : Fin 17) (h : (5 : Fin 17) ≠ b) :
    seam 5 b = true := by
  refine cases17 (P := fun x => (5 : Fin 17) ≠ x → seam 5 x = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b h
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro unequal; exact False.elim (unequal rfl)
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel

private theorem seam_checked_6 (b : Fin 17) (h : (6 : Fin 17) ≠ b) :
    seam 6 b = true := by
  refine cases17 (P := fun x => (6 : Fin 17) ≠ x → seam 6 x = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b h
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro unequal; exact False.elim (unequal rfl)
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel

private theorem seam_checked_7 (b : Fin 17) (h : (7 : Fin 17) ≠ b) :
    seam 7 b = true := by
  refine cases17 (P := fun x => (7 : Fin 17) ≠ x → seam 7 x = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b h
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro unequal; exact False.elim (unequal rfl)
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel

private theorem seam_checked_8 (b : Fin 17) (h : (8 : Fin 17) ≠ b) :
    seam 8 b = true := by
  refine cases17 (P := fun x => (8 : Fin 17) ≠ x → seam 8 x = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b h
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro unequal; exact False.elim (unequal rfl)
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel

private theorem seam_checked_9 (b : Fin 17) (h : (9 : Fin 17) ≠ b) :
    seam 9 b = true := by
  refine cases17 (P := fun x => (9 : Fin 17) ≠ x → seam 9 x = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b h
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro unequal; exact False.elim (unequal rfl)
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel

private theorem seam_checked_10 (b : Fin 17) (h : (10 : Fin 17) ≠ b) :
    seam 10 b = true := by
  refine cases17 (P := fun x => (10 : Fin 17) ≠ x → seam 10 x = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b h
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro unequal; exact False.elim (unequal rfl)
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel

private theorem seam_checked_11 (b : Fin 17) (h : (11 : Fin 17) ≠ b) :
    seam 11 b = true := by
  refine cases17 (P := fun x => (11 : Fin 17) ≠ x → seam 11 x = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b h
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro unequal; exact False.elim (unequal rfl)
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel

private theorem seam_checked_12 (b : Fin 17) (h : (12 : Fin 17) ≠ b) :
    seam 12 b = true := by
  refine cases17 (P := fun x => (12 : Fin 17) ≠ x → seam 12 x = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b h
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro unequal; exact False.elim (unequal rfl)
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel

private theorem seam_checked_13 (b : Fin 17) (h : (13 : Fin 17) ≠ b) :
    seam 13 b = true := by
  refine cases17 (P := fun x => (13 : Fin 17) ≠ x → seam 13 x = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b h
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro unequal; exact False.elim (unequal rfl)
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel

private theorem seam_checked_14 (b : Fin 17) (h : (14 : Fin 17) ≠ b) :
    seam 14 b = true := by
  refine cases17 (P := fun x => (14 : Fin 17) ≠ x → seam 14 x = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b h
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro unequal; exact False.elim (unequal rfl)
  · intro _; decide +kernel
  · intro _; decide +kernel

private theorem seam_checked_15 (b : Fin 17) (h : (15 : Fin 17) ≠ b) :
    seam 15 b = true := by
  refine cases17 (P := fun x => (15 : Fin 17) ≠ x → seam 15 x = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b h
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro unequal; exact False.elim (unequal rfl)
  · intro _; decide +kernel

private theorem seam_checked_16 (b : Fin 17) (h : (16 : Fin 17) ≠ b) :
    seam 16 b = true := by
  refine cases17 (P := fun x => (16 : Fin 17) ≠ x → seam 16 x = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b h
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro unequal; exact False.elim (unequal rfl)

private theorem seam_checked (a b : Fin 17) (h : a ≠ b) : seam a b = true := by
  refine cases17 (P := fun x => x ≠ b → seam x b = true)
    (seam_checked_0 b) (seam_checked_1 b) (seam_checked_2 b) (seam_checked_3 b)
    (seam_checked_4 b) (seam_checked_5 b) (seam_checked_6 b) (seam_checked_7 b)
    (seam_checked_8 b) (seam_checked_9 b) (seam_checked_10 b) (seam_checked_11 b)
    (seam_checked_12 b) (seam_checked_13 b) (seam_checked_14 b) (seam_checked_15 b)
    (seam_checked_16 b)
    a h

private theorem key_eq {a b c d : Fin 17} {phase phase' : Nat}
    (same : ∀ j < 19, Upper.ReadWindow code a b phase j =
      Upper.ReadWindow code c d phase' j) :
    key a b phase = key c d phase' := by
  have mapped : (List.range 19).map (Upper.ReadWindow code a b phase) =
      (List.range 19).map (Upper.ReadWindow code c d phase') :=
    List.map_congr_left (fun j hj => same j (List.mem_range.mp hj))
  simpa only [key, List.foldl_map, Function.comp_def] using
    congrArg (List.foldl (fun total digit => 5 * total + digit) 0) mapped

private theorem decoded (a b : Fin 17) (unequal : a ≠ b) (phase : Nat)
    (bound : phase < 256) : decodeKey (key a b phase) = label a b phase := by
  by_cases hi : phase < 238
  · have he : key a b phase = key a a phase := by
      apply key_eq
      intro j hj
      simp [Upper.ReadWindow, show phase + j < 256 by omega]
    have hl : label a b phase = label a a phase := by
      simp [label, Upper.Decode, next, show ¬250 ≤ phase by omega]
    rw [he, hl]
    exact beq_iff_eq.mp (List.all_eq_true.mp (interior_checked a) phase
      (List.mem_range.mpr hi))
  · exact beq_iff_eq.mp (List.all_eq_true.mp (seam_checked a b unequal) phase
      (List.mem_range'.mpr ⟨phase - 238, by omega, by omega⟩))

theorem anchored : Upper.Anchored code next := by
  intro a b c d hab hcd phase phase' hp hp' equal
  have labels : label a b phase = label c d phase' :=
    (decoded a b hab phase hp).symm.trans
      ((congrArg decodeKey (key_eq equal)).trans (decoded c d hcd phase' hp'))
  unfold label at labels
  have l := (Upper.Decode next phase a b).isLt
  have r := (Upper.Decode next phase' c d).isLt
  exact ⟨by omega, Fin.ext (by omega)⟩

#print axioms anchored
end Tangrams.ConcreteWindow17
