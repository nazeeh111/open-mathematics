import ResidualFlags
import ResidualMatch
import WeightWords

namespace Tangrams.Exceptional

open Upper ConcreteWindow17

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem reduceResidual {a b : Fin 17} {s n : Nat} {stream : Nat → Nat}
    (check : windowMatches a b s n stream = true)
    (rejected : ¬ PairedFactor stream 0 n) :
    ¬ PairedFactor (ReadWindow code a b 0) s n := by
  intro paired
  apply rejected
  apply pairedFactor_transfer id _ paired
  intro j hj
  simpa only [Nat.zero_add, id_eq] using
    beq_iff_eq.mp (List.all_eq_true.mp check j (List.mem_range.mpr hj))

private theorem reject_0_1_133_20 :
    ¬ PairedFactor (ReadWindow code 0 1 0) 133 20 :=
  reduceResidual match_0_1_133_20 WeightWords.reject_0

private theorem reject_0_1_147_16 :
    ¬ PairedFactor (ReadWindow code 0 1 0) 147 16 :=
  reduceResidual match_0_1_147_16 WeightWords.reject_1

private theorem reject_0_1_148_24 :
    ¬ PairedFactor (ReadWindow code 0 1 0) 148 24 :=
  reduceResidual match_0_1_148_24 WeightWords.reject_2

private theorem reject_0_1_151_16 :
    ¬ PairedFactor (ReadWindow code 0 1 0) 151 16 :=
  reduceResidual match_0_1_151_16 WeightWords.reject_3

private theorem reject_0_1_152_16 :
    ¬ PairedFactor (ReadWindow code 0 1 0) 152 16 :=
  reduceResidual match_0_1_152_16 WeightWords.reject_4

private theorem reject_0_1_198_22 :
    ¬ PairedFactor (ReadWindow code 0 1 0) 198 22 :=
  reduceResidual match_0_1_198_22 WeightWords.reject_5

private theorem reject_0_1_199_22 :
    ¬ PairedFactor (ReadWindow code 0 1 0) 199 22 :=
  reduceResidual match_0_1_199_22 WeightWords.reject_6

private theorem reject_0_1_209_18 :
    ¬ PairedFactor (ReadWindow code 0 1 0) 209 18 :=
  reduceResidual match_0_1_209_18 WeightWords.reject_7

private theorem reject_join_0_1 {s n : Nat}
    (member : (s, n) ∈ positions_0_1) :
    ¬ PairedFactor (ReadWindow code 0 1 0) s n := by
  simp only [positions_0_1, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_0_1_133_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_0_1_147_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_0_1_148_24
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_0_1_151_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_0_1_152_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_0_1_198_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_0_1_199_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_0_1_209_18

private theorem reject_0_9_255_24 :
    ¬ PairedFactor (ReadWindow code 0 9 0) 255 24 :=
  reduceResidual match_0_9_255_24 WeightWords.reject_8

private theorem reject_join_0_9 {s n : Nat}
    (member : (s, n) ∈ positions_0_9) :
    ¬ PairedFactor (ReadWindow code 0 9 0) s n := by
  simp only [positions_0_9, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_0_9_255_24

private theorem reject_row_0 {b : Fin 17} {s n : Nat}
    (member : (s, n) ∈ row_0 b) :
    ¬ PairedFactor (ReadWindow code 0 b 0) s n := by
  unfold row_0 at member
  by_cases h1 : b = 1
  · rw [if_pos h1] at member
    subst b; exact reject_join_0_1 member
  rw [if_neg h1] at member
  by_cases h9 : b = 9
  · rw [if_pos h9] at member
    subst b; exact reject_join_0_9 member
  rw [if_neg h9] at member
  exact False.elim (List.not_mem_nil member)

private theorem reject_1_2_8_18 :
    ¬ PairedFactor (ReadWindow code 1 2 0) 8 18 :=
  reduceResidual match_1_2_8_18 WeightWords.reject_9

private theorem reject_1_2_13_26 :
    ¬ PairedFactor (ReadWindow code 1 2 0) 13 26 :=
  reduceResidual match_1_2_13_26 WeightWords.reject_10

private theorem reject_1_2_14_24 :
    ¬ PairedFactor (ReadWindow code 1 2 0) 14 24 :=
  reduceResidual match_1_2_14_24 WeightWords.reject_11

private theorem reject_1_2_67_24 :
    ¬ PairedFactor (ReadWindow code 1 2 0) 67 24 :=
  reduceResidual match_1_2_67_24 WeightWords.reject_12

private theorem reject_1_2_117_20 :
    ¬ PairedFactor (ReadWindow code 1 2 0) 117 20 :=
  reduceResidual match_1_2_117_20 WeightWords.reject_13

private theorem reject_1_2_130_18 :
    ¬ PairedFactor (ReadWindow code 1 2 0) 130 18 :=
  reduceResidual match_1_2_130_18 WeightWords.reject_14

private theorem reject_1_2_134_16 :
    ¬ PairedFactor (ReadWindow code 1 2 0) 134 16 :=
  reduceResidual match_1_2_134_16 WeightWords.reject_15

private theorem reject_1_2_242_34 :
    ¬ PairedFactor (ReadWindow code 1 2 0) 242 34 :=
  reduceResidual match_1_2_242_34 WeightWords.reject_16

private theorem reject_1_2_243_34 :
    ¬ PairedFactor (ReadWindow code 1 2 0) 243 34 :=
  reduceResidual match_1_2_243_34 WeightWords.reject_17

private theorem reject_1_2_245_26 :
    ¬ PairedFactor (ReadWindow code 1 2 0) 245 26 :=
  reduceResidual match_1_2_245_26 WeightWords.reject_18

private theorem reject_join_1_2 {s n : Nat}
    (member : (s, n) ∈ positions_1_2) :
    ¬ PairedFactor (ReadWindow code 1 2 0) s n := by
  simp only [positions_1_2, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same | same | same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_1_2_8_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_1_2_13_26
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_1_2_14_24
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_1_2_67_24
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_1_2_117_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_1_2_130_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_1_2_134_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_1_2_242_34
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_1_2_243_34
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_1_2_245_26

private theorem reject_1_4_252_30 :
    ¬ PairedFactor (ReadWindow code 1 4 0) 252 30 :=
  reduceResidual match_1_4_252_30 WeightWords.reject_19

private theorem reject_1_4_253_28 :
    ¬ PairedFactor (ReadWindow code 1 4 0) 253 28 :=
  reduceResidual match_1_4_253_28 WeightWords.reject_20

private theorem reject_join_1_4 {s n : Nat}
    (member : (s, n) ∈ positions_1_4) :
    ¬ PairedFactor (ReadWindow code 1 4 0) s n := by
  simp only [positions_1_4, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_1_4_252_30
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_1_4_253_28

private theorem reject_1_6_252_20 :
    ¬ PairedFactor (ReadWindow code 1 6 0) 252 20 :=
  reduceResidual match_1_6_252_20 WeightWords.reject_21

private theorem reject_1_6_255_18 :
    ¬ PairedFactor (ReadWindow code 1 6 0) 255 18 :=
  reduceResidual match_1_6_255_18 WeightWords.reject_22

private theorem reject_join_1_6 {s n : Nat}
    (member : (s, n) ∈ positions_1_6) :
    ¬ PairedFactor (ReadWindow code 1 6 0) s n := by
  simp only [positions_1_6, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_1_6_252_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_1_6_255_18

private theorem reject_1_7_254_20 :
    ¬ PairedFactor (ReadWindow code 1 7 0) 254 20 :=
  reduceResidual match_1_7_254_20 WeightWords.reject_23

private theorem reject_join_1_7 {s n : Nat}
    (member : (s, n) ∈ positions_1_7) :
    ¬ PairedFactor (ReadWindow code 1 7 0) s n := by
  simp only [positions_1_7, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_1_7_254_20

private theorem reject_row_1 {b : Fin 17} {s n : Nat}
    (member : (s, n) ∈ row_1 b) :
    ¬ PairedFactor (ReadWindow code 1 b 0) s n := by
  unfold row_1 at member
  by_cases h2 : b = 2
  · rw [if_pos h2] at member
    subst b; exact reject_join_1_2 member
  rw [if_neg h2] at member
  by_cases h4 : b = 4
  · rw [if_pos h4] at member
    subst b; exact reject_join_1_4 member
  rw [if_neg h4] at member
  by_cases h6 : b = 6
  · rw [if_pos h6] at member
    subst b; exact reject_join_1_6 member
  rw [if_neg h6] at member
  by_cases h7 : b = 7
  · rw [if_pos h7] at member
    subst b; exact reject_join_1_7 member
  rw [if_neg h7] at member
  exact False.elim (List.not_mem_nil member)

private theorem reject_2_3_80_18 :
    ¬ PairedFactor (ReadWindow code 2 3 0) 80 18 :=
  reduceResidual match_2_3_80_18 WeightWords.reject_24

private theorem reject_2_3_114_20 :
    ¬ PairedFactor (ReadWindow code 2 3 0) 114 20 :=
  reduceResidual match_2_3_114_20 WeightWords.reject_25

private theorem reject_2_3_121_18 :
    ¬ PairedFactor (ReadWindow code 2 3 0) 121 18 :=
  reduceResidual match_2_3_121_18 WeightWords.reject_26

private theorem reject_2_3_187_22 :
    ¬ PairedFactor (ReadWindow code 2 3 0) 187 22 :=
  reduceResidual match_2_3_187_22 WeightWords.reject_27

private theorem reject_2_3_188_22 :
    ¬ PairedFactor (ReadWindow code 2 3 0) 188 22 :=
  reduceResidual match_2_3_188_22 WeightWords.reject_28

private theorem reject_join_2_3 {s n : Nat}
    (member : (s, n) ∈ positions_2_3) :
    ¬ PairedFactor (ReadWindow code 2 3 0) s n := by
  simp only [positions_2_3, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_2_3_80_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_2_3_114_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_2_3_121_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_2_3_187_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_2_3_188_22

private theorem reject_2_6_255_16 :
    ¬ PairedFactor (ReadWindow code 2 6 0) 255 16 :=
  reduceResidual match_2_6_255_16 WeightWords.reject_29

private theorem reject_join_2_6 {s n : Nat}
    (member : (s, n) ∈ positions_2_6) :
    ¬ PairedFactor (ReadWindow code 2 6 0) s n := by
  simp only [positions_2_6, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_2_6_255_16

private theorem reject_row_2 {b : Fin 17} {s n : Nat}
    (member : (s, n) ∈ row_2 b) :
    ¬ PairedFactor (ReadWindow code 2 b 0) s n := by
  unfold row_2 at member
  by_cases h3 : b = 3
  · rw [if_pos h3] at member
    subst b; exact reject_join_2_3 member
  rw [if_neg h3] at member
  by_cases h6 : b = 6
  · rw [if_pos h6] at member
    subst b; exact reject_join_2_6 member
  rw [if_neg h6] at member
  exact False.elim (List.not_mem_nil member)

private theorem reject_3_4_58_20 :
    ¬ PairedFactor (ReadWindow code 3 4 0) 58 20 :=
  reduceResidual match_3_4_58_20 WeightWords.reject_30

private theorem reject_3_4_94_20 :
    ¬ PairedFactor (ReadWindow code 3 4 0) 94 20 :=
  reduceResidual match_3_4_94_20 WeightWords.reject_31

private theorem reject_3_4_95_18 :
    ¬ PairedFactor (ReadWindow code 3 4 0) 95 18 :=
  reduceResidual match_3_4_95_18 WeightWords.reject_32

private theorem reject_3_4_155_16 :
    ¬ PairedFactor (ReadWindow code 3 4 0) 155 16 :=
  reduceResidual match_3_4_155_16 WeightWords.reject_33

private theorem reject_3_4_161_18 :
    ¬ PairedFactor (ReadWindow code 3 4 0) 161 18 :=
  reduceResidual match_3_4_161_18 WeightWords.reject_34

private theorem reject_3_4_173_18 :
    ¬ PairedFactor (ReadWindow code 3 4 0) 173 18 :=
  reduceResidual match_3_4_173_18 WeightWords.reject_35

private theorem reject_3_4_174_18 :
    ¬ PairedFactor (ReadWindow code 3 4 0) 174 18 :=
  reduceResidual match_3_4_174_18 WeightWords.reject_36

private theorem reject_join_3_4 {s n : Nat}
    (member : (s, n) ∈ positions_3_4) :
    ¬ PairedFactor (ReadWindow code 3 4 0) s n := by
  simp only [positions_3_4, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_3_4_58_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_3_4_94_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_3_4_95_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_3_4_155_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_3_4_161_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_3_4_173_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_3_4_174_18

private theorem reject_3_6_255_16 :
    ¬ PairedFactor (ReadWindow code 3 6 0) 255 16 :=
  reduceResidual match_3_6_255_16 WeightWords.reject_29

private theorem reject_join_3_6 {s n : Nat}
    (member : (s, n) ∈ positions_3_6) :
    ¬ PairedFactor (ReadWindow code 3 6 0) s n := by
  simp only [positions_3_6, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_3_6_255_16

private theorem reject_row_3 {b : Fin 17} {s n : Nat}
    (member : (s, n) ∈ row_3 b) :
    ¬ PairedFactor (ReadWindow code 3 b 0) s n := by
  unfold row_3 at member
  by_cases h4 : b = 4
  · rw [if_pos h4] at member
    subst b; exact reject_join_3_4 member
  rw [if_neg h4] at member
  by_cases h6 : b = 6
  · rw [if_pos h6] at member
    subst b; exact reject_join_3_6 member
  rw [if_neg h6] at member
  exact False.elim (List.not_mem_nil member)

private theorem reject_4_5_1_28 :
    ¬ PairedFactor (ReadWindow code 4 5 0) 1 28 :=
  reduceResidual match_4_5_1_28 WeightWords.reject_37

private theorem reject_4_5_2_28 :
    ¬ PairedFactor (ReadWindow code 4 5 0) 2 28 :=
  reduceResidual match_4_5_2_28 WeightWords.reject_38

private theorem reject_4_5_11_24 :
    ¬ PairedFactor (ReadWindow code 4 5 0) 11 24 :=
  reduceResidual match_4_5_11_24 WeightWords.reject_39

private theorem reject_4_5_12_24 :
    ¬ PairedFactor (ReadWindow code 4 5 0) 12 24 :=
  reduceResidual match_4_5_12_24 WeightWords.reject_40

private theorem reject_4_5_102_16 :
    ¬ PairedFactor (ReadWindow code 4 5 0) 102 16 :=
  reduceResidual match_4_5_102_16 WeightWords.reject_41

private theorem reject_4_5_120_20 :
    ¬ PairedFactor (ReadWindow code 4 5 0) 120 20 :=
  reduceResidual match_4_5_120_20 WeightWords.reject_42

private theorem reject_4_5_129_18 :
    ¬ PairedFactor (ReadWindow code 4 5 0) 129 18 :=
  reduceResidual match_4_5_129_18 WeightWords.reject_43

private theorem reject_4_5_130_18 :
    ¬ PairedFactor (ReadWindow code 4 5 0) 130 18 :=
  reduceResidual match_4_5_130_18 WeightWords.reject_44

private theorem reject_join_4_5 {s n : Nat}
    (member : (s, n) ∈ positions_4_5) :
    ¬ PairedFactor (ReadWindow code 4 5 0) s n := by
  simp only [positions_4_5, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_4_5_1_28
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_4_5_2_28
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_4_5_11_24
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_4_5_12_24
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_4_5_102_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_4_5_120_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_4_5_129_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_4_5_130_18

private theorem reject_4_6_255_16 :
    ¬ PairedFactor (ReadWindow code 4 6 0) 255 16 :=
  reduceResidual match_4_6_255_16 WeightWords.reject_29

private theorem reject_join_4_6 {s n : Nat}
    (member : (s, n) ∈ positions_4_6) :
    ¬ PairedFactor (ReadWindow code 4 6 0) s n := by
  simp only [positions_4_6, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_4_6_255_16

private theorem reject_row_4 {b : Fin 17} {s n : Nat}
    (member : (s, n) ∈ row_4 b) :
    ¬ PairedFactor (ReadWindow code 4 b 0) s n := by
  unfold row_4 at member
  by_cases h5 : b = 5
  · rw [if_pos h5] at member
    subst b; exact reject_join_4_5 member
  rw [if_neg h5] at member
  by_cases h6 : b = 6
  · rw [if_pos h6] at member
    subst b; exact reject_join_4_6 member
  rw [if_neg h6] at member
  exact False.elim (List.not_mem_nil member)

private theorem reject_5_6_10_20 :
    ¬ PairedFactor (ReadWindow code 5 6 0) 10 20 :=
  reduceResidual match_5_6_10_20 WeightWords.reject_45

private theorem reject_5_6_44_20 :
    ¬ PairedFactor (ReadWindow code 5 6 0) 44 20 :=
  reduceResidual match_5_6_44_20 WeightWords.reject_46

private theorem reject_5_6_73_16 :
    ¬ PairedFactor (ReadWindow code 5 6 0) 73 16 :=
  reduceResidual match_5_6_73_16 WeightWords.reject_47

private theorem reject_5_6_74_16 :
    ¬ PairedFactor (ReadWindow code 5 6 0) 74 16 :=
  reduceResidual match_5_6_74_16 WeightWords.reject_48

private theorem reject_5_6_78_18 :
    ¬ PairedFactor (ReadWindow code 5 6 0) 78 18 :=
  reduceResidual match_5_6_78_18 WeightWords.reject_49

private theorem reject_5_6_79_18 :
    ¬ PairedFactor (ReadWindow code 5 6 0) 79 18 :=
  reduceResidual match_5_6_79_18 WeightWords.reject_50

private theorem reject_5_6_120_18 :
    ¬ PairedFactor (ReadWindow code 5 6 0) 120 18 :=
  reduceResidual match_5_6_120_18 WeightWords.reject_51

private theorem reject_5_6_121_16 :
    ¬ PairedFactor (ReadWindow code 5 6 0) 121 16 :=
  reduceResidual match_5_6_121_16 WeightWords.reject_52

private theorem reject_5_6_136_20 :
    ¬ PairedFactor (ReadWindow code 5 6 0) 136 20 :=
  reduceResidual match_5_6_136_20 WeightWords.reject_53

private theorem reject_5_6_160_22 :
    ¬ PairedFactor (ReadWindow code 5 6 0) 160 22 :=
  reduceResidual match_5_6_160_22 WeightWords.reject_54

private theorem reject_5_6_161_20 :
    ¬ PairedFactor (ReadWindow code 5 6 0) 161 20 :=
  reduceResidual match_5_6_161_20 WeightWords.reject_55

private theorem reject_5_6_198_16 :
    ¬ PairedFactor (ReadWindow code 5 6 0) 198 16 :=
  reduceResidual match_5_6_198_16 WeightWords.reject_56

private theorem reject_5_6_201_24 :
    ¬ PairedFactor (ReadWindow code 5 6 0) 201 24 :=
  reduceResidual match_5_6_201_24 WeightWords.reject_57

private theorem reject_5_6_255_16 :
    ¬ PairedFactor (ReadWindow code 5 6 0) 255 16 :=
  reduceResidual match_5_6_255_16 WeightWords.reject_29

private theorem reject_join_5_6 {s n : Nat}
    (member : (s, n) ∈ positions_5_6) :
    ¬ PairedFactor (ReadWindow code 5 6 0) s n := by
  simp only [positions_5_6, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same | same | same | same | same | same | same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_5_6_10_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_5_6_44_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_5_6_73_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_5_6_74_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_5_6_78_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_5_6_79_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_5_6_120_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_5_6_121_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_5_6_136_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_5_6_160_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_5_6_161_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_5_6_198_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_5_6_201_24
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_5_6_255_16

private theorem reject_row_5 {b : Fin 17} {s n : Nat}
    (member : (s, n) ∈ row_5 b) :
    ¬ PairedFactor (ReadWindow code 5 b 0) s n := by
  unfold row_5 at member
  by_cases h6 : b = 6
  · rw [if_pos h6] at member
    subst b; exact reject_join_5_6 member
  rw [if_neg h6] at member
  exact False.elim (List.not_mem_nil member)

private theorem reject_6_7_7_16 :
    ¬ PairedFactor (ReadWindow code 6 7 0) 7 16 :=
  reduceResidual match_6_7_7_16 WeightWords.reject_58

private theorem reject_6_7_32_18 :
    ¬ PairedFactor (ReadWindow code 6 7 0) 32 18 :=
  reduceResidual match_6_7_32_18 WeightWords.reject_59

private theorem reject_6_7_61_16 :
    ¬ PairedFactor (ReadWindow code 6 7 0) 61 16 :=
  reduceResidual match_6_7_61_16 WeightWords.reject_60

private theorem reject_6_7_62_16 :
    ¬ PairedFactor (ReadWindow code 6 7 0) 62 16 :=
  reduceResidual match_6_7_62_16 WeightWords.reject_61

private theorem reject_6_7_64_20 :
    ¬ PairedFactor (ReadWindow code 6 7 0) 64 20 :=
  reduceResidual match_6_7_64_20 WeightWords.reject_62

private theorem reject_6_7_86_22 :
    ¬ PairedFactor (ReadWindow code 6 7 0) 86 22 :=
  reduceResidual match_6_7_86_22 WeightWords.reject_63

private theorem reject_6_7_89_22 :
    ¬ PairedFactor (ReadWindow code 6 7 0) 89 22 :=
  reduceResidual match_6_7_89_22 WeightWords.reject_64

private theorem reject_6_7_90_22 :
    ¬ PairedFactor (ReadWindow code 6 7 0) 90 22 :=
  reduceResidual match_6_7_90_22 WeightWords.reject_65

private theorem reject_6_7_152_16 :
    ¬ PairedFactor (ReadWindow code 6 7 0) 152 16 :=
  reduceResidual match_6_7_152_16 WeightWords.reject_66

private theorem reject_6_7_153_16 :
    ¬ PairedFactor (ReadWindow code 6 7 0) 153 16 :=
  reduceResidual match_6_7_153_16 WeightWords.reject_67

private theorem reject_6_7_212_16 :
    ¬ PairedFactor (ReadWindow code 6 7 0) 212 16 :=
  reduceResidual match_6_7_212_16 WeightWords.reject_68

private theorem reject_join_6_7 {s n : Nat}
    (member : (s, n) ∈ positions_6_7) :
    ¬ PairedFactor (ReadWindow code 6 7 0) s n := by
  simp only [positions_6_7, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same | same | same | same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_6_7_7_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_6_7_32_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_6_7_61_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_6_7_62_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_6_7_64_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_6_7_86_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_6_7_89_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_6_7_90_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_6_7_152_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_6_7_153_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_6_7_212_16

private theorem reject_row_6 {b : Fin 17} {s n : Nat}
    (member : (s, n) ∈ row_6 b) :
    ¬ PairedFactor (ReadWindow code 6 b 0) s n := by
  unfold row_6 at member
  by_cases h7 : b = 7
  · rw [if_pos h7] at member
    subst b; exact reject_join_6_7 member
  rw [if_neg h7] at member
  exact False.elim (List.not_mem_nil member)

private theorem reject_7_6_255_16 :
    ¬ PairedFactor (ReadWindow code 7 6 0) 255 16 :=
  reduceResidual match_7_6_255_16 WeightWords.reject_29

private theorem reject_join_7_6 {s n : Nat}
    (member : (s, n) ∈ positions_7_6) :
    ¬ PairedFactor (ReadWindow code 7 6 0) s n := by
  simp only [positions_7_6, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_7_6_255_16

private theorem reject_7_8_4_18 :
    ¬ PairedFactor (ReadWindow code 7 8 0) 4 18 :=
  reduceResidual match_7_8_4_18 WeightWords.reject_69

private theorem reject_7_8_24_20 :
    ¬ PairedFactor (ReadWindow code 7 8 0) 24 20 :=
  reduceResidual match_7_8_24_20 WeightWords.reject_70

private theorem reject_7_8_25_20 :
    ¬ PairedFactor (ReadWindow code 7 8 0) 25 20 :=
  reduceResidual match_7_8_25_20 WeightWords.reject_71

private theorem reject_7_8_89_22 :
    ¬ PairedFactor (ReadWindow code 7 8 0) 89 22 :=
  reduceResidual match_7_8_89_22 WeightWords.reject_72

private theorem reject_7_8_97_20 :
    ¬ PairedFactor (ReadWindow code 7 8 0) 97 20 :=
  reduceResidual match_7_8_97_20 WeightWords.reject_73

private theorem reject_7_8_98_20 :
    ¬ PairedFactor (ReadWindow code 7 8 0) 98 20 :=
  reduceResidual match_7_8_98_20 WeightWords.reject_74

private theorem reject_7_8_130_20 :
    ¬ PairedFactor (ReadWindow code 7 8 0) 130 20 :=
  reduceResidual match_7_8_130_20 WeightWords.reject_75

private theorem reject_7_8_144_20 :
    ¬ PairedFactor (ReadWindow code 7 8 0) 144 20 :=
  reduceResidual match_7_8_144_20 WeightWords.reject_76

private theorem reject_7_8_165_18 :
    ¬ PairedFactor (ReadWindow code 7 8 0) 165 18 :=
  reduceResidual match_7_8_165_18 WeightWords.reject_77

private theorem reject_7_8_179_16 :
    ¬ PairedFactor (ReadWindow code 7 8 0) 179 16 :=
  reduceResidual match_7_8_179_16 WeightWords.reject_78

private theorem reject_7_8_183_16 :
    ¬ PairedFactor (ReadWindow code 7 8 0) 183 16 :=
  reduceResidual match_7_8_183_16 WeightWords.reject_79

private theorem reject_7_8_185_18 :
    ¬ PairedFactor (ReadWindow code 7 8 0) 185 18 :=
  reduceResidual match_7_8_185_18 WeightWords.reject_80

private theorem reject_7_8_186_18 :
    ¬ PairedFactor (ReadWindow code 7 8 0) 186 18 :=
  reduceResidual match_7_8_186_18 WeightWords.reject_81

private theorem reject_7_8_207_16 :
    ¬ PairedFactor (ReadWindow code 7 8 0) 207 16 :=
  reduceResidual match_7_8_207_16 WeightWords.reject_82

private theorem reject_7_8_208_16 :
    ¬ PairedFactor (ReadWindow code 7 8 0) 208 16 :=
  reduceResidual match_7_8_208_16 WeightWords.reject_83

private theorem reject_7_8_230_22 :
    ¬ PairedFactor (ReadWindow code 7 8 0) 230 22 :=
  reduceResidual match_7_8_230_22 WeightWords.reject_84

private theorem reject_7_8_231_22 :
    ¬ PairedFactor (ReadWindow code 7 8 0) 231 22 :=
  reduceResidual match_7_8_231_22 WeightWords.reject_85

private theorem reject_join_7_8 {s n : Nat}
    (member : (s, n) ∈ positions_7_8) :
    ¬ PairedFactor (ReadWindow code 7 8 0) s n := by
  simp only [positions_7_8, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same | same | same | same | same | same | same | same | same | same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_7_8_4_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_7_8_24_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_7_8_25_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_7_8_89_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_7_8_97_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_7_8_98_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_7_8_130_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_7_8_144_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_7_8_165_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_7_8_179_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_7_8_183_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_7_8_185_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_7_8_186_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_7_8_207_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_7_8_208_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_7_8_230_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_7_8_231_22

private theorem reject_row_7 {b : Fin 17} {s n : Nat}
    (member : (s, n) ∈ row_7 b) :
    ¬ PairedFactor (ReadWindow code 7 b 0) s n := by
  unfold row_7 at member
  by_cases h6 : b = 6
  · rw [if_pos h6] at member
    subst b; exact reject_join_7_6 member
  rw [if_neg h6] at member
  by_cases h8 : b = 8
  · rw [if_pos h8] at member
    subst b; exact reject_join_7_8 member
  rw [if_neg h8] at member
  exact False.elim (List.not_mem_nil member)

private theorem reject_8_6_255_16 :
    ¬ PairedFactor (ReadWindow code 8 6 0) 255 16 :=
  reduceResidual match_8_6_255_16 WeightWords.reject_29

private theorem reject_join_8_6 {s n : Nat}
    (member : (s, n) ∈ positions_8_6) :
    ¬ PairedFactor (ReadWindow code 8 6 0) s n := by
  simp only [positions_8_6, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_8_6_255_16

private theorem reject_8_9_7_20 :
    ¬ PairedFactor (ReadWindow code 8 9 0) 7 20 :=
  reduceResidual match_8_9_7_20 WeightWords.reject_86

private theorem reject_8_9_59_18 :
    ¬ PairedFactor (ReadWindow code 8 9 0) 59 18 :=
  reduceResidual match_8_9_59_18 WeightWords.reject_87

private theorem reject_8_9_60_18 :
    ¬ PairedFactor (ReadWindow code 8 9 0) 60 18 :=
  reduceResidual match_8_9_60_18 WeightWords.reject_88

private theorem reject_8_9_67_24 :
    ¬ PairedFactor (ReadWindow code 8 9 0) 67 24 :=
  reduceResidual match_8_9_67_24 WeightWords.reject_89

private theorem reject_8_9_69_24 :
    ¬ PairedFactor (ReadWindow code 8 9 0) 69 24 :=
  reduceResidual match_8_9_69_24 WeightWords.reject_90

private theorem reject_8_9_72_20 :
    ¬ PairedFactor (ReadWindow code 8 9 0) 72 20 :=
  reduceResidual match_8_9_72_20 WeightWords.reject_91

private theorem reject_8_9_110_16 :
    ¬ PairedFactor (ReadWindow code 8 9 0) 110 16 :=
  reduceResidual match_8_9_110_16 WeightWords.reject_92

private theorem reject_8_9_111_16 :
    ¬ PairedFactor (ReadWindow code 8 9 0) 111 16 :=
  reduceResidual match_8_9_111_16 WeightWords.reject_93

private theorem reject_8_9_132_16 :
    ¬ PairedFactor (ReadWindow code 8 9 0) 132 16 :=
  reduceResidual match_8_9_132_16 WeightWords.reject_94

private theorem reject_8_9_133_16 :
    ¬ PairedFactor (ReadWindow code 8 9 0) 133 16 :=
  reduceResidual match_8_9_133_16 WeightWords.reject_95

private theorem reject_8_9_134_18 :
    ¬ PairedFactor (ReadWindow code 8 9 0) 134 18 :=
  reduceResidual match_8_9_134_18 WeightWords.reject_96

private theorem reject_8_9_135_20 :
    ¬ PairedFactor (ReadWindow code 8 9 0) 135 20 :=
  reduceResidual match_8_9_135_20 WeightWords.reject_97

private theorem reject_8_9_142_20 :
    ¬ PairedFactor (ReadWindow code 8 9 0) 142 20 :=
  reduceResidual match_8_9_142_20 WeightWords.reject_98

private theorem reject_8_9_216_16 :
    ¬ PairedFactor (ReadWindow code 8 9 0) 216 16 :=
  reduceResidual match_8_9_216_16 WeightWords.reject_99

private theorem reject_8_9_217_16 :
    ¬ PairedFactor (ReadWindow code 8 9 0) 217 16 :=
  reduceResidual match_8_9_217_16 WeightWords.reject_100

private theorem reject_8_9_227_20 :
    ¬ PairedFactor (ReadWindow code 8 9 0) 227 20 :=
  reduceResidual match_8_9_227_20 WeightWords.reject_101

private theorem reject_join_8_9 {s n : Nat}
    (member : (s, n) ∈ positions_8_9) :
    ¬ PairedFactor (ReadWindow code 8 9 0) s n := by
  simp only [positions_8_9, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same | same | same | same | same | same | same | same | same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_8_9_7_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_8_9_59_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_8_9_60_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_8_9_67_24
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_8_9_69_24
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_8_9_72_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_8_9_110_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_8_9_111_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_8_9_132_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_8_9_133_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_8_9_134_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_8_9_135_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_8_9_142_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_8_9_216_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_8_9_217_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_8_9_227_20

private theorem reject_row_8 {b : Fin 17} {s n : Nat}
    (member : (s, n) ∈ row_8 b) :
    ¬ PairedFactor (ReadWindow code 8 b 0) s n := by
  unfold row_8 at member
  by_cases h6 : b = 6
  · rw [if_pos h6] at member
    subst b; exact reject_join_8_6 member
  rw [if_neg h6] at member
  by_cases h9 : b = 9
  · rw [if_pos h9] at member
    subst b; exact reject_join_8_9 member
  rw [if_neg h9] at member
  exact False.elim (List.not_mem_nil member)

private theorem reject_9_0_241_18 :
    ¬ PairedFactor (ReadWindow code 9 0 0) 241 18 :=
  reduceResidual match_9_0_241_18 WeightWords.reject_102

private theorem reject_join_9_0 {s n : Nat}
    (member : (s, n) ∈ positions_9_0) :
    ¬ PairedFactor (ReadWindow code 9 0 0) s n := by
  simp only [positions_9_0, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_9_0_241_18

private theorem reject_9_1_241_18 :
    ¬ PairedFactor (ReadWindow code 9 1 0) 241 18 :=
  reduceResidual match_9_1_241_18 WeightWords.reject_102

private theorem reject_join_9_1 {s n : Nat}
    (member : (s, n) ∈ positions_9_1) :
    ¬ PairedFactor (ReadWindow code 9 1 0) s n := by
  simp only [positions_9_1, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_9_1_241_18

private theorem reject_9_2_241_18 :
    ¬ PairedFactor (ReadWindow code 9 2 0) 241 18 :=
  reduceResidual match_9_2_241_18 WeightWords.reject_102

private theorem reject_join_9_2 {s n : Nat}
    (member : (s, n) ∈ positions_9_2) :
    ¬ PairedFactor (ReadWindow code 9 2 0) s n := by
  simp only [positions_9_2, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_9_2_241_18

private theorem reject_9_3_241_18 :
    ¬ PairedFactor (ReadWindow code 9 3 0) 241 18 :=
  reduceResidual match_9_3_241_18 WeightWords.reject_102

private theorem reject_join_9_3 {s n : Nat}
    (member : (s, n) ∈ positions_9_3) :
    ¬ PairedFactor (ReadWindow code 9 3 0) s n := by
  simp only [positions_9_3, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_9_3_241_18

private theorem reject_9_4_241_18 :
    ¬ PairedFactor (ReadWindow code 9 4 0) 241 18 :=
  reduceResidual match_9_4_241_18 WeightWords.reject_102

private theorem reject_join_9_4 {s n : Nat}
    (member : (s, n) ∈ positions_9_4) :
    ¬ PairedFactor (ReadWindow code 9 4 0) s n := by
  simp only [positions_9_4, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_9_4_241_18

private theorem reject_9_5_241_18 :
    ¬ PairedFactor (ReadWindow code 9 5 0) 241 18 :=
  reduceResidual match_9_5_241_18 WeightWords.reject_102

private theorem reject_join_9_5 {s n : Nat}
    (member : (s, n) ∈ positions_9_5) :
    ¬ PairedFactor (ReadWindow code 9 5 0) s n := by
  simp only [positions_9_5, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_9_5_241_18

private theorem reject_9_6_241_18 :
    ¬ PairedFactor (ReadWindow code 9 6 0) 241 18 :=
  reduceResidual match_9_6_241_18 WeightWords.reject_102

private theorem reject_9_6_255_18 :
    ¬ PairedFactor (ReadWindow code 9 6 0) 255 18 :=
  reduceResidual match_9_6_255_18 WeightWords.reject_22

private theorem reject_join_9_6 {s n : Nat}
    (member : (s, n) ∈ positions_9_6) :
    ¬ PairedFactor (ReadWindow code 9 6 0) s n := by
  simp only [positions_9_6, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_9_6_241_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_9_6_255_18

private theorem reject_9_7_241_18 :
    ¬ PairedFactor (ReadWindow code 9 7 0) 241 18 :=
  reduceResidual match_9_7_241_18 WeightWords.reject_102

private theorem reject_9_7_254_20 :
    ¬ PairedFactor (ReadWindow code 9 7 0) 254 20 :=
  reduceResidual match_9_7_254_20 WeightWords.reject_23

private theorem reject_join_9_7 {s n : Nat}
    (member : (s, n) ∈ positions_9_7) :
    ¬ PairedFactor (ReadWindow code 9 7 0) s n := by
  simp only [positions_9_7, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_9_7_241_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_9_7_254_20

private theorem reject_9_8_241_18 :
    ¬ PairedFactor (ReadWindow code 9 8 0) 241 18 :=
  reduceResidual match_9_8_241_18 WeightWords.reject_102

private theorem reject_join_9_8 {s n : Nat}
    (member : (s, n) ∈ positions_9_8) :
    ¬ PairedFactor (ReadWindow code 9 8 0) s n := by
  simp only [positions_9_8, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_9_8_241_18

private theorem reject_9_10_1_20 :
    ¬ PairedFactor (ReadWindow code 9 10 0) 1 20 :=
  reduceResidual match_9_10_1_20 WeightWords.reject_103

private theorem reject_9_10_35_20 :
    ¬ PairedFactor (ReadWindow code 9 10 0) 35 20 :=
  reduceResidual match_9_10_35_20 WeightWords.reject_104

private theorem reject_9_10_47_20 :
    ¬ PairedFactor (ReadWindow code 9 10 0) 47 20 :=
  reduceResidual match_9_10_47_20 WeightWords.reject_105

private theorem reject_9_10_106_18 :
    ¬ PairedFactor (ReadWindow code 9 10 0) 106 18 :=
  reduceResidual match_9_10_106_18 WeightWords.reject_106

private theorem reject_9_10_166_20 :
    ¬ PairedFactor (ReadWindow code 9 10 0) 166 20 :=
  reduceResidual match_9_10_166_20 WeightWords.reject_107

private theorem reject_9_10_167_22 :
    ¬ PairedFactor (ReadWindow code 9 10 0) 167 22 :=
  reduceResidual match_9_10_167_22 WeightWords.reject_108

private theorem reject_9_10_168_22 :
    ¬ PairedFactor (ReadWindow code 9 10 0) 168 22 :=
  reduceResidual match_9_10_168_22 WeightWords.reject_109

private theorem reject_9_10_169_22 :
    ¬ PairedFactor (ReadWindow code 9 10 0) 169 22 :=
  reduceResidual match_9_10_169_22 WeightWords.reject_110

private theorem reject_9_10_194_24 :
    ¬ PairedFactor (ReadWindow code 9 10 0) 194 24 :=
  reduceResidual match_9_10_194_24 WeightWords.reject_111

private theorem reject_9_10_241_18 :
    ¬ PairedFactor (ReadWindow code 9 10 0) 241 18 :=
  reduceResidual match_9_10_241_18 WeightWords.reject_102

private theorem reject_join_9_10 {s n : Nat}
    (member : (s, n) ∈ positions_9_10) :
    ¬ PairedFactor (ReadWindow code 9 10 0) s n := by
  simp only [positions_9_10, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same | same | same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_9_10_1_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_9_10_35_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_9_10_47_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_9_10_106_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_9_10_166_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_9_10_167_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_9_10_168_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_9_10_169_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_9_10_194_24
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_9_10_241_18

private theorem reject_9_11_241_18 :
    ¬ PairedFactor (ReadWindow code 9 11 0) 241 18 :=
  reduceResidual match_9_11_241_18 WeightWords.reject_102

private theorem reject_join_9_11 {s n : Nat}
    (member : (s, n) ∈ positions_9_11) :
    ¬ PairedFactor (ReadWindow code 9 11 0) s n := by
  simp only [positions_9_11, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_9_11_241_18

private theorem reject_9_12_241_18 :
    ¬ PairedFactor (ReadWindow code 9 12 0) 241 18 :=
  reduceResidual match_9_12_241_18 WeightWords.reject_102

private theorem reject_join_9_12 {s n : Nat}
    (member : (s, n) ∈ positions_9_12) :
    ¬ PairedFactor (ReadWindow code 9 12 0) s n := by
  simp only [positions_9_12, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_9_12_241_18

private theorem reject_9_13_241_18 :
    ¬ PairedFactor (ReadWindow code 9 13 0) 241 18 :=
  reduceResidual match_9_13_241_18 WeightWords.reject_102

private theorem reject_join_9_13 {s n : Nat}
    (member : (s, n) ∈ positions_9_13) :
    ¬ PairedFactor (ReadWindow code 9 13 0) s n := by
  simp only [positions_9_13, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_9_13_241_18

private theorem reject_9_14_241_18 :
    ¬ PairedFactor (ReadWindow code 9 14 0) 241 18 :=
  reduceResidual match_9_14_241_18 WeightWords.reject_102

private theorem reject_join_9_14 {s n : Nat}
    (member : (s, n) ∈ positions_9_14) :
    ¬ PairedFactor (ReadWindow code 9 14 0) s n := by
  simp only [positions_9_14, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_9_14_241_18

private theorem reject_9_15_241_18 :
    ¬ PairedFactor (ReadWindow code 9 15 0) 241 18 :=
  reduceResidual match_9_15_241_18 WeightWords.reject_102

private theorem reject_join_9_15 {s n : Nat}
    (member : (s, n) ∈ positions_9_15) :
    ¬ PairedFactor (ReadWindow code 9 15 0) s n := by
  simp only [positions_9_15, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_9_15_241_18

private theorem reject_9_16_241_18 :
    ¬ PairedFactor (ReadWindow code 9 16 0) 241 18 :=
  reduceResidual match_9_16_241_18 WeightWords.reject_102

private theorem reject_join_9_16 {s n : Nat}
    (member : (s, n) ∈ positions_9_16) :
    ¬ PairedFactor (ReadWindow code 9 16 0) s n := by
  simp only [positions_9_16, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_9_16_241_18

private theorem reject_row_9 {b : Fin 17} {s n : Nat}
    (member : (s, n) ∈ row_9 b) :
    ¬ PairedFactor (ReadWindow code 9 b 0) s n := by
  unfold row_9 at member
  by_cases h0 : b = 0
  · rw [if_pos h0] at member
    subst b; exact reject_join_9_0 member
  rw [if_neg h0] at member
  by_cases h1 : b = 1
  · rw [if_pos h1] at member
    subst b; exact reject_join_9_1 member
  rw [if_neg h1] at member
  by_cases h2 : b = 2
  · rw [if_pos h2] at member
    subst b; exact reject_join_9_2 member
  rw [if_neg h2] at member
  by_cases h3 : b = 3
  · rw [if_pos h3] at member
    subst b; exact reject_join_9_3 member
  rw [if_neg h3] at member
  by_cases h4 : b = 4
  · rw [if_pos h4] at member
    subst b; exact reject_join_9_4 member
  rw [if_neg h4] at member
  by_cases h5 : b = 5
  · rw [if_pos h5] at member
    subst b; exact reject_join_9_5 member
  rw [if_neg h5] at member
  by_cases h6 : b = 6
  · rw [if_pos h6] at member
    subst b; exact reject_join_9_6 member
  rw [if_neg h6] at member
  by_cases h7 : b = 7
  · rw [if_pos h7] at member
    subst b; exact reject_join_9_7 member
  rw [if_neg h7] at member
  by_cases h8 : b = 8
  · rw [if_pos h8] at member
    subst b; exact reject_join_9_8 member
  rw [if_neg h8] at member
  by_cases h10 : b = 10
  · rw [if_pos h10] at member
    subst b; exact reject_join_9_10 member
  rw [if_neg h10] at member
  by_cases h11 : b = 11
  · rw [if_pos h11] at member
    subst b; exact reject_join_9_11 member
  rw [if_neg h11] at member
  by_cases h12 : b = 12
  · rw [if_pos h12] at member
    subst b; exact reject_join_9_12 member
  rw [if_neg h12] at member
  by_cases h13 : b = 13
  · rw [if_pos h13] at member
    subst b; exact reject_join_9_13 member
  rw [if_neg h13] at member
  by_cases h14 : b = 14
  · rw [if_pos h14] at member
    subst b; exact reject_join_9_14 member
  rw [if_neg h14] at member
  by_cases h15 : b = 15
  · rw [if_pos h15] at member
    subst b; exact reject_join_9_15 member
  rw [if_neg h15] at member
  by_cases h16 : b = 16
  · rw [if_pos h16] at member
    subst b; exact reject_join_9_16 member
  rw [if_neg h16] at member
  exact False.elim (List.not_mem_nil member)

private theorem reject_10_6_255_16 :
    ¬ PairedFactor (ReadWindow code 10 6 0) 255 16 :=
  reduceResidual match_10_6_255_16 WeightWords.reject_29

private theorem reject_join_10_6 {s n : Nat}
    (member : (s, n) ∈ positions_10_6) :
    ¬ PairedFactor (ReadWindow code 10 6 0) s n := by
  simp only [positions_10_6, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_10_6_255_16

private theorem reject_10_11_202_18 :
    ¬ PairedFactor (ReadWindow code 10 11 0) 202 18 :=
  reduceResidual match_10_11_202_18 WeightWords.reject_112

private theorem reject_10_11_211_24 :
    ¬ PairedFactor (ReadWindow code 10 11 0) 211 24 :=
  reduceResidual match_10_11_211_24 WeightWords.reject_113

private theorem reject_join_10_11 {s n : Nat}
    (member : (s, n) ∈ positions_10_11) :
    ¬ PairedFactor (ReadWindow code 10 11 0) s n := by
  simp only [positions_10_11, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_10_11_202_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_10_11_211_24

private theorem reject_row_10 {b : Fin 17} {s n : Nat}
    (member : (s, n) ∈ row_10 b) :
    ¬ PairedFactor (ReadWindow code 10 b 0) s n := by
  unfold row_10 at member
  by_cases h6 : b = 6
  · rw [if_pos h6] at member
    subst b; exact reject_join_10_6 member
  rw [if_neg h6] at member
  by_cases h11 : b = 11
  · rw [if_pos h11] at member
    subst b; exact reject_join_10_11 member
  rw [if_neg h11] at member
  exact False.elim (List.not_mem_nil member)

private theorem reject_11_0_247_16 :
    ¬ PairedFactor (ReadWindow code 11 0 0) 247 16 :=
  reduceResidual match_11_0_247_16 WeightWords.reject_114

private theorem reject_11_0_248_16 :
    ¬ PairedFactor (ReadWindow code 11 0 0) 248 16 :=
  reduceResidual match_11_0_248_16 WeightWords.reject_115

private theorem reject_join_11_0 {s n : Nat}
    (member : (s, n) ∈ positions_11_0) :
    ¬ PairedFactor (ReadWindow code 11 0 0) s n := by
  simp only [positions_11_0, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_0_247_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_0_248_16

private theorem reject_11_1_247_16 :
    ¬ PairedFactor (ReadWindow code 11 1 0) 247 16 :=
  reduceResidual match_11_1_247_16 WeightWords.reject_114

private theorem reject_11_1_248_16 :
    ¬ PairedFactor (ReadWindow code 11 1 0) 248 16 :=
  reduceResidual match_11_1_248_16 WeightWords.reject_115

private theorem reject_join_11_1 {s n : Nat}
    (member : (s, n) ∈ positions_11_1) :
    ¬ PairedFactor (ReadWindow code 11 1 0) s n := by
  simp only [positions_11_1, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_1_247_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_1_248_16

private theorem reject_11_2_247_16 :
    ¬ PairedFactor (ReadWindow code 11 2 0) 247 16 :=
  reduceResidual match_11_2_247_16 WeightWords.reject_114

private theorem reject_11_2_248_16 :
    ¬ PairedFactor (ReadWindow code 11 2 0) 248 16 :=
  reduceResidual match_11_2_248_16 WeightWords.reject_115

private theorem reject_join_11_2 {s n : Nat}
    (member : (s, n) ∈ positions_11_2) :
    ¬ PairedFactor (ReadWindow code 11 2 0) s n := by
  simp only [positions_11_2, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_2_247_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_2_248_16

private theorem reject_11_3_247_16 :
    ¬ PairedFactor (ReadWindow code 11 3 0) 247 16 :=
  reduceResidual match_11_3_247_16 WeightWords.reject_114

private theorem reject_11_3_248_16 :
    ¬ PairedFactor (ReadWindow code 11 3 0) 248 16 :=
  reduceResidual match_11_3_248_16 WeightWords.reject_115

private theorem reject_join_11_3 {s n : Nat}
    (member : (s, n) ∈ positions_11_3) :
    ¬ PairedFactor (ReadWindow code 11 3 0) s n := by
  simp only [positions_11_3, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_3_247_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_3_248_16

private theorem reject_11_4_247_16 :
    ¬ PairedFactor (ReadWindow code 11 4 0) 247 16 :=
  reduceResidual match_11_4_247_16 WeightWords.reject_114

private theorem reject_11_4_248_16 :
    ¬ PairedFactor (ReadWindow code 11 4 0) 248 16 :=
  reduceResidual match_11_4_248_16 WeightWords.reject_115

private theorem reject_11_4_253_18 :
    ¬ PairedFactor (ReadWindow code 11 4 0) 253 18 :=
  reduceResidual match_11_4_253_18 WeightWords.reject_116

private theorem reject_join_11_4 {s n : Nat}
    (member : (s, n) ∈ positions_11_4) :
    ¬ PairedFactor (ReadWindow code 11 4 0) s n := by
  simp only [positions_11_4, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_4_247_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_4_248_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_4_253_18

private theorem reject_11_5_247_16 :
    ¬ PairedFactor (ReadWindow code 11 5 0) 247 16 :=
  reduceResidual match_11_5_247_16 WeightWords.reject_114

private theorem reject_11_5_248_16 :
    ¬ PairedFactor (ReadWindow code 11 5 0) 248 16 :=
  reduceResidual match_11_5_248_16 WeightWords.reject_115

private theorem reject_join_11_5 {s n : Nat}
    (member : (s, n) ∈ positions_11_5) :
    ¬ PairedFactor (ReadWindow code 11 5 0) s n := by
  simp only [positions_11_5, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_5_247_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_5_248_16

private theorem reject_11_6_247_16 :
    ¬ PairedFactor (ReadWindow code 11 6 0) 247 16 :=
  reduceResidual match_11_6_247_16 WeightWords.reject_114

private theorem reject_11_6_248_16 :
    ¬ PairedFactor (ReadWindow code 11 6 0) 248 16 :=
  reduceResidual match_11_6_248_16 WeightWords.reject_115

private theorem reject_11_6_255_16 :
    ¬ PairedFactor (ReadWindow code 11 6 0) 255 16 :=
  reduceResidual match_11_6_255_16 WeightWords.reject_29

private theorem reject_join_11_6 {s n : Nat}
    (member : (s, n) ∈ positions_11_6) :
    ¬ PairedFactor (ReadWindow code 11 6 0) s n := by
  simp only [positions_11_6, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_6_247_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_6_248_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_6_255_16

private theorem reject_11_7_247_16 :
    ¬ PairedFactor (ReadWindow code 11 7 0) 247 16 :=
  reduceResidual match_11_7_247_16 WeightWords.reject_114

private theorem reject_11_7_248_16 :
    ¬ PairedFactor (ReadWindow code 11 7 0) 248 16 :=
  reduceResidual match_11_7_248_16 WeightWords.reject_115

private theorem reject_join_11_7 {s n : Nat}
    (member : (s, n) ∈ positions_11_7) :
    ¬ PairedFactor (ReadWindow code 11 7 0) s n := by
  simp only [positions_11_7, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_7_247_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_7_248_16

private theorem reject_11_8_247_16 :
    ¬ PairedFactor (ReadWindow code 11 8 0) 247 16 :=
  reduceResidual match_11_8_247_16 WeightWords.reject_114

private theorem reject_11_8_248_16 :
    ¬ PairedFactor (ReadWindow code 11 8 0) 248 16 :=
  reduceResidual match_11_8_248_16 WeightWords.reject_115

private theorem reject_join_11_8 {s n : Nat}
    (member : (s, n) ∈ positions_11_8) :
    ¬ PairedFactor (ReadWindow code 11 8 0) s n := by
  simp only [positions_11_8, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_8_247_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_8_248_16

private theorem reject_11_9_247_16 :
    ¬ PairedFactor (ReadWindow code 11 9 0) 247 16 :=
  reduceResidual match_11_9_247_16 WeightWords.reject_114

private theorem reject_11_9_248_16 :
    ¬ PairedFactor (ReadWindow code 11 9 0) 248 16 :=
  reduceResidual match_11_9_248_16 WeightWords.reject_115

private theorem reject_join_11_9 {s n : Nat}
    (member : (s, n) ∈ positions_11_9) :
    ¬ PairedFactor (ReadWindow code 11 9 0) s n := by
  simp only [positions_11_9, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_9_247_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_9_248_16

private theorem reject_11_10_247_16 :
    ¬ PairedFactor (ReadWindow code 11 10 0) 247 16 :=
  reduceResidual match_11_10_247_16 WeightWords.reject_114

private theorem reject_11_10_248_16 :
    ¬ PairedFactor (ReadWindow code 11 10 0) 248 16 :=
  reduceResidual match_11_10_248_16 WeightWords.reject_115

private theorem reject_join_11_10 {s n : Nat}
    (member : (s, n) ∈ positions_11_10) :
    ¬ PairedFactor (ReadWindow code 11 10 0) s n := by
  simp only [positions_11_10, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_10_247_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_10_248_16

private theorem reject_11_12_97_18 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 97 18 :=
  reduceResidual match_11_12_97_18 WeightWords.reject_117

private theorem reject_11_12_126_20 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 126 20 :=
  reduceResidual match_11_12_126_20 WeightWords.reject_118

private theorem reject_11_12_127_20 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 127 20 :=
  reduceResidual match_11_12_127_20 WeightWords.reject_119

private theorem reject_11_12_128_20 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 128 20 :=
  reduceResidual match_11_12_128_20 WeightWords.reject_120

private theorem reject_11_12_129_22 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 129 22 :=
  reduceResidual match_11_12_129_22 WeightWords.reject_121

private theorem reject_11_12_139_16 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 139 16 :=
  reduceResidual match_11_12_139_16 WeightWords.reject_122

private theorem reject_11_12_140_16 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 140 16 :=
  reduceResidual match_11_12_140_16 WeightWords.reject_123

private theorem reject_11_12_141_16 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 141 16 :=
  reduceResidual match_11_12_141_16 WeightWords.reject_124

private theorem reject_11_12_160_18 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 160 18 :=
  reduceResidual match_11_12_160_18 WeightWords.reject_125

private theorem reject_11_12_161_16 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 161 16 :=
  reduceResidual match_11_12_161_16 WeightWords.reject_126

private theorem reject_11_12_165_16 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 165 16 :=
  reduceResidual match_11_12_165_16 WeightWords.reject_127

private theorem reject_11_12_178_22 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 178 22 :=
  reduceResidual match_11_12_178_22 WeightWords.reject_128

private theorem reject_11_12_182_20 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 182 20 :=
  reduceResidual match_11_12_182_20 WeightWords.reject_129

private theorem reject_11_12_183_20 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 183 20 :=
  reduceResidual match_11_12_183_20 WeightWords.reject_130

private theorem reject_11_12_186_18 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 186 18 :=
  reduceResidual match_11_12_186_18 WeightWords.reject_131

private theorem reject_11_12_187_18 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 187 18 :=
  reduceResidual match_11_12_187_18 WeightWords.reject_132

private theorem reject_11_12_211_18 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 211 18 :=
  reduceResidual match_11_12_211_18 WeightWords.reject_133

private theorem reject_11_12_247_16 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 247 16 :=
  reduceResidual match_11_12_247_16 WeightWords.reject_114

private theorem reject_11_12_248_16 :
    ¬ PairedFactor (ReadWindow code 11 12 0) 248 16 :=
  reduceResidual match_11_12_248_16 WeightWords.reject_115

private theorem reject_join_11_12 {s n : Nat}
    (member : (s, n) ∈ positions_11_12) :
    ¬ PairedFactor (ReadWindow code 11 12 0) s n := by
  simp only [positions_11_12, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same | same | same | same | same | same | same | same | same | same | same | same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_97_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_126_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_127_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_128_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_129_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_139_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_140_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_141_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_160_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_161_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_165_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_178_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_182_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_183_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_186_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_187_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_211_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_247_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_12_248_16

private theorem reject_11_13_247_16 :
    ¬ PairedFactor (ReadWindow code 11 13 0) 247 16 :=
  reduceResidual match_11_13_247_16 WeightWords.reject_114

private theorem reject_11_13_248_16 :
    ¬ PairedFactor (ReadWindow code 11 13 0) 248 16 :=
  reduceResidual match_11_13_248_16 WeightWords.reject_115

private theorem reject_join_11_13 {s n : Nat}
    (member : (s, n) ∈ positions_11_13) :
    ¬ PairedFactor (ReadWindow code 11 13 0) s n := by
  simp only [positions_11_13, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_13_247_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_13_248_16

private theorem reject_11_14_247_16 :
    ¬ PairedFactor (ReadWindow code 11 14 0) 247 16 :=
  reduceResidual match_11_14_247_16 WeightWords.reject_114

private theorem reject_11_14_248_16 :
    ¬ PairedFactor (ReadWindow code 11 14 0) 248 16 :=
  reduceResidual match_11_14_248_16 WeightWords.reject_115

private theorem reject_join_11_14 {s n : Nat}
    (member : (s, n) ∈ positions_11_14) :
    ¬ PairedFactor (ReadWindow code 11 14 0) s n := by
  simp only [positions_11_14, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_14_247_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_14_248_16

private theorem reject_11_15_247_16 :
    ¬ PairedFactor (ReadWindow code 11 15 0) 247 16 :=
  reduceResidual match_11_15_247_16 WeightWords.reject_114

private theorem reject_11_15_248_16 :
    ¬ PairedFactor (ReadWindow code 11 15 0) 248 16 :=
  reduceResidual match_11_15_248_16 WeightWords.reject_115

private theorem reject_join_11_15 {s n : Nat}
    (member : (s, n) ∈ positions_11_15) :
    ¬ PairedFactor (ReadWindow code 11 15 0) s n := by
  simp only [positions_11_15, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_15_247_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_15_248_16

private theorem reject_11_16_247_16 :
    ¬ PairedFactor (ReadWindow code 11 16 0) 247 16 :=
  reduceResidual match_11_16_247_16 WeightWords.reject_114

private theorem reject_11_16_248_16 :
    ¬ PairedFactor (ReadWindow code 11 16 0) 248 16 :=
  reduceResidual match_11_16_248_16 WeightWords.reject_115

private theorem reject_join_11_16 {s n : Nat}
    (member : (s, n) ∈ positions_11_16) :
    ¬ PairedFactor (ReadWindow code 11 16 0) s n := by
  simp only [positions_11_16, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_16_247_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_11_16_248_16

private theorem reject_row_11 {b : Fin 17} {s n : Nat}
    (member : (s, n) ∈ row_11 b) :
    ¬ PairedFactor (ReadWindow code 11 b 0) s n := by
  unfold row_11 at member
  by_cases h0 : b = 0
  · rw [if_pos h0] at member
    subst b; exact reject_join_11_0 member
  rw [if_neg h0] at member
  by_cases h1 : b = 1
  · rw [if_pos h1] at member
    subst b; exact reject_join_11_1 member
  rw [if_neg h1] at member
  by_cases h2 : b = 2
  · rw [if_pos h2] at member
    subst b; exact reject_join_11_2 member
  rw [if_neg h2] at member
  by_cases h3 : b = 3
  · rw [if_pos h3] at member
    subst b; exact reject_join_11_3 member
  rw [if_neg h3] at member
  by_cases h4 : b = 4
  · rw [if_pos h4] at member
    subst b; exact reject_join_11_4 member
  rw [if_neg h4] at member
  by_cases h5 : b = 5
  · rw [if_pos h5] at member
    subst b; exact reject_join_11_5 member
  rw [if_neg h5] at member
  by_cases h6 : b = 6
  · rw [if_pos h6] at member
    subst b; exact reject_join_11_6 member
  rw [if_neg h6] at member
  by_cases h7 : b = 7
  · rw [if_pos h7] at member
    subst b; exact reject_join_11_7 member
  rw [if_neg h7] at member
  by_cases h8 : b = 8
  · rw [if_pos h8] at member
    subst b; exact reject_join_11_8 member
  rw [if_neg h8] at member
  by_cases h9 : b = 9
  · rw [if_pos h9] at member
    subst b; exact reject_join_11_9 member
  rw [if_neg h9] at member
  by_cases h10 : b = 10
  · rw [if_pos h10] at member
    subst b; exact reject_join_11_10 member
  rw [if_neg h10] at member
  by_cases h12 : b = 12
  · rw [if_pos h12] at member
    subst b; exact reject_join_11_12 member
  rw [if_neg h12] at member
  by_cases h13 : b = 13
  · rw [if_pos h13] at member
    subst b; exact reject_join_11_13 member
  rw [if_neg h13] at member
  by_cases h14 : b = 14
  · rw [if_pos h14] at member
    subst b; exact reject_join_11_14 member
  rw [if_neg h14] at member
  by_cases h15 : b = 15
  · rw [if_pos h15] at member
    subst b; exact reject_join_11_15 member
  rw [if_neg h15] at member
  by_cases h16 : b = 16
  · rw [if_pos h16] at member
    subst b; exact reject_join_11_16 member
  rw [if_neg h16] at member
  exact False.elim (List.not_mem_nil member)

private theorem reject_12_6_255_16 :
    ¬ PairedFactor (ReadWindow code 12 6 0) 255 16 :=
  reduceResidual match_12_6_255_16 WeightWords.reject_29

private theorem reject_join_12_6 {s n : Nat}
    (member : (s, n) ∈ positions_12_6) :
    ¬ PairedFactor (ReadWindow code 12 6 0) s n := by
  simp only [positions_12_6, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_12_6_255_16

private theorem reject_12_13_14_24 :
    ¬ PairedFactor (ReadWindow code 12 13 0) 14 24 :=
  reduceResidual match_12_13_14_24 WeightWords.reject_134

private theorem reject_12_13_15_22 :
    ¬ PairedFactor (ReadWindow code 12 13 0) 15 22 :=
  reduceResidual match_12_13_15_22 WeightWords.reject_135

private theorem reject_12_13_92_16 :
    ¬ PairedFactor (ReadWindow code 12 13 0) 92 16 :=
  reduceResidual match_12_13_92_16 WeightWords.reject_136

private theorem reject_12_13_106_16 :
    ¬ PairedFactor (ReadWindow code 12 13 0) 106 16 :=
  reduceResidual match_12_13_106_16 WeightWords.reject_137

private theorem reject_12_13_149_18 :
    ¬ PairedFactor (ReadWindow code 12 13 0) 149 18 :=
  reduceResidual match_12_13_149_18 WeightWords.reject_138

private theorem reject_12_13_178_18 :
    ¬ PairedFactor (ReadWindow code 12 13 0) 178 18 :=
  reduceResidual match_12_13_178_18 WeightWords.reject_139

private theorem reject_12_13_223_22 :
    ¬ PairedFactor (ReadWindow code 12 13 0) 223 22 :=
  reduceResidual match_12_13_223_22 WeightWords.reject_140

private theorem reject_join_12_13 {s n : Nat}
    (member : (s, n) ∈ positions_12_13) :
    ¬ PairedFactor (ReadWindow code 12 13 0) s n := by
  simp only [positions_12_13, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_12_13_14_24
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_12_13_15_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_12_13_92_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_12_13_106_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_12_13_149_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_12_13_178_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_12_13_223_22

private theorem reject_row_12 {b : Fin 17} {s n : Nat}
    (member : (s, n) ∈ row_12 b) :
    ¬ PairedFactor (ReadWindow code 12 b 0) s n := by
  unfold row_12 at member
  by_cases h6 : b = 6
  · rw [if_pos h6] at member
    subst b; exact reject_join_12_6 member
  rw [if_neg h6] at member
  by_cases h13 : b = 13
  · rw [if_pos h13] at member
    subst b; exact reject_join_12_13 member
  rw [if_neg h13] at member
  exact False.elim (List.not_mem_nil member)

private theorem reject_13_6_254_24 :
    ¬ PairedFactor (ReadWindow code 13 6 0) 254 24 :=
  reduceResidual match_13_6_254_24 WeightWords.reject_141

private theorem reject_13_6_255_18 :
    ¬ PairedFactor (ReadWindow code 13 6 0) 255 18 :=
  reduceResidual match_13_6_255_18 WeightWords.reject_22

private theorem reject_join_13_6 {s n : Nat}
    (member : (s, n) ∈ positions_13_6) :
    ¬ PairedFactor (ReadWindow code 13 6 0) s n := by
  simp only [positions_13_6, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_13_6_254_24
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_13_6_255_18

private theorem reject_13_14_10_16 :
    ¬ PairedFactor (ReadWindow code 13 14 0) 10 16 :=
  reduceResidual match_13_14_10_16 WeightWords.reject_142

private theorem reject_13_14_13_20 :
    ¬ PairedFactor (ReadWindow code 13 14 0) 13 20 :=
  reduceResidual match_13_14_13_20 WeightWords.reject_143

private theorem reject_13_14_14_20 :
    ¬ PairedFactor (ReadWindow code 13 14 0) 14 20 :=
  reduceResidual match_13_14_14_20 WeightWords.reject_144

private theorem reject_13_14_38_16 :
    ¬ PairedFactor (ReadWindow code 13 14 0) 38 16 :=
  reduceResidual match_13_14_38_16 WeightWords.reject_145

private theorem reject_13_14_130_18 :
    ¬ PairedFactor (ReadWindow code 13 14 0) 130 18 :=
  reduceResidual match_13_14_130_18 WeightWords.reject_146

private theorem reject_13_14_183_22 :
    ¬ PairedFactor (ReadWindow code 13 14 0) 183 22 :=
  reduceResidual match_13_14_183_22 WeightWords.reject_147

private theorem reject_13_14_186_22 :
    ¬ PairedFactor (ReadWindow code 13 14 0) 186 22 :=
  reduceResidual match_13_14_186_22 WeightWords.reject_148

private theorem reject_13_14_194_18 :
    ¬ PairedFactor (ReadWindow code 13 14 0) 194 18 :=
  reduceResidual match_13_14_194_18 WeightWords.reject_149

private theorem reject_13_14_214_18 :
    ¬ PairedFactor (ReadWindow code 13 14 0) 214 18 :=
  reduceResidual match_13_14_214_18 WeightWords.reject_150

private theorem reject_join_13_14 {s n : Nat}
    (member : (s, n) ∈ positions_13_14) :
    ¬ PairedFactor (ReadWindow code 13 14 0) s n := by
  simp only [positions_13_14, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same | same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_13_14_10_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_13_14_13_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_13_14_14_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_13_14_38_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_13_14_130_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_13_14_183_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_13_14_186_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_13_14_194_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_13_14_214_18

private theorem reject_row_13 {b : Fin 17} {s n : Nat}
    (member : (s, n) ∈ row_13 b) :
    ¬ PairedFactor (ReadWindow code 13 b 0) s n := by
  unfold row_13 at member
  by_cases h6 : b = 6
  · rw [if_pos h6] at member
    subst b; exact reject_join_13_6 member
  rw [if_neg h6] at member
  by_cases h14 : b = 14
  · rw [if_pos h14] at member
    subst b; exact reject_join_13_14 member
  rw [if_neg h14] at member
  exact False.elim (List.not_mem_nil member)

private theorem reject_14_6_254_24 :
    ¬ PairedFactor (ReadWindow code 14 6 0) 254 24 :=
  reduceResidual match_14_6_254_24 WeightWords.reject_141

private theorem reject_14_6_255_18 :
    ¬ PairedFactor (ReadWindow code 14 6 0) 255 18 :=
  reduceResidual match_14_6_255_18 WeightWords.reject_22

private theorem reject_join_14_6 {s n : Nat}
    (member : (s, n) ∈ positions_14_6) :
    ¬ PairedFactor (ReadWindow code 14 6 0) s n := by
  simp only [positions_14_6, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_14_6_254_24
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_14_6_255_18

private theorem reject_14_9_253_28 :
    ¬ PairedFactor (ReadWindow code 14 9 0) 253 28 :=
  reduceResidual match_14_9_253_28 WeightWords.reject_151

private theorem reject_join_14_9 {s n : Nat}
    (member : (s, n) ∈ positions_14_9) :
    ¬ PairedFactor (ReadWindow code 14 9 0) s n := by
  simp only [positions_14_9, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_14_9_253_28

private theorem reject_14_15_70_22 :
    ¬ PairedFactor (ReadWindow code 14 15 0) 70 22 :=
  reduceResidual match_14_15_70_22 WeightWords.reject_152

private theorem reject_14_15_142_18 :
    ¬ PairedFactor (ReadWindow code 14 15 0) 142 18 :=
  reduceResidual match_14_15_142_18 WeightWords.reject_153

private theorem reject_14_15_144_22 :
    ¬ PairedFactor (ReadWindow code 14 15 0) 144 22 :=
  reduceResidual match_14_15_144_22 WeightWords.reject_154

private theorem reject_14_15_204_24 :
    ¬ PairedFactor (ReadWindow code 14 15 0) 204 24 :=
  reduceResidual match_14_15_204_24 WeightWords.reject_155

private theorem reject_14_15_227_20 :
    ¬ PairedFactor (ReadWindow code 14 15 0) 227 20 :=
  reduceResidual match_14_15_227_20 WeightWords.reject_156

private theorem reject_14_15_229_20 :
    ¬ PairedFactor (ReadWindow code 14 15 0) 229 20 :=
  reduceResidual match_14_15_229_20 WeightWords.reject_157

private theorem reject_14_15_230_20 :
    ¬ PairedFactor (ReadWindow code 14 15 0) 230 20 :=
  reduceResidual match_14_15_230_20 WeightWords.reject_158

private theorem reject_14_15_231_20 :
    ¬ PairedFactor (ReadWindow code 14 15 0) 231 20 :=
  reduceResidual match_14_15_231_20 WeightWords.reject_159

private theorem reject_join_14_15 {s n : Nat}
    (member : (s, n) ∈ positions_14_15) :
    ¬ PairedFactor (ReadWindow code 14 15 0) s n := by
  simp only [positions_14_15, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_14_15_70_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_14_15_142_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_14_15_144_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_14_15_204_24
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_14_15_227_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_14_15_229_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_14_15_230_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_14_15_231_20

private theorem reject_row_14 {b : Fin 17} {s n : Nat}
    (member : (s, n) ∈ row_14 b) :
    ¬ PairedFactor (ReadWindow code 14 b 0) s n := by
  unfold row_14 at member
  by_cases h6 : b = 6
  · rw [if_pos h6] at member
    subst b; exact reject_join_14_6 member
  rw [if_neg h6] at member
  by_cases h9 : b = 9
  · rw [if_pos h9] at member
    subst b; exact reject_join_14_9 member
  rw [if_neg h9] at member
  by_cases h15 : b = 15
  · rw [if_pos h15] at member
    subst b; exact reject_join_14_15 member
  rw [if_neg h15] at member
  exact False.elim (List.not_mem_nil member)

private theorem reject_15_2_248_18 :
    ¬ PairedFactor (ReadWindow code 15 2 0) 248 18 :=
  reduceResidual match_15_2_248_18 WeightWords.reject_160

private theorem reject_join_15_2 {s n : Nat}
    (member : (s, n) ∈ positions_15_2) :
    ¬ PairedFactor (ReadWindow code 15 2 0) s n := by
  simp only [positions_15_2, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_15_2_248_18

private theorem reject_15_6_255_16 :
    ¬ PairedFactor (ReadWindow code 15 6 0) 255 16 :=
  reduceResidual match_15_6_255_16 WeightWords.reject_29

private theorem reject_join_15_6 {s n : Nat}
    (member : (s, n) ∈ positions_15_6) :
    ¬ PairedFactor (ReadWindow code 15 6 0) s n := by
  simp only [positions_15_6, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_15_6_255_16

private theorem reject_15_10_248_18 :
    ¬ PairedFactor (ReadWindow code 15 10 0) 248 18 :=
  reduceResidual match_15_10_248_18 WeightWords.reject_160

private theorem reject_join_15_10 {s n : Nat}
    (member : (s, n) ∈ positions_15_10) :
    ¬ PairedFactor (ReadWindow code 15 10 0) s n := by
  simp only [positions_15_10, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_15_10_248_18

private theorem reject_15_14_248_18 :
    ¬ PairedFactor (ReadWindow code 15 14 0) 248 18 :=
  reduceResidual match_15_14_248_18 WeightWords.reject_160

private theorem reject_join_15_14 {s n : Nat}
    (member : (s, n) ∈ positions_15_14) :
    ¬ PairedFactor (ReadWindow code 15 14 0) s n := by
  simp only [positions_15_14, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_15_14_248_18

private theorem reject_15_16_31_16 :
    ¬ PairedFactor (ReadWindow code 15 16 0) 31 16 :=
  reduceResidual match_15_16_31_16 WeightWords.reject_161

private theorem reject_15_16_44_20 :
    ¬ PairedFactor (ReadWindow code 15 16 0) 44 20 :=
  reduceResidual match_15_16_44_20 WeightWords.reject_162

private theorem reject_15_16_45_18 :
    ¬ PairedFactor (ReadWindow code 15 16 0) 45 18 :=
  reduceResidual match_15_16_45_18 WeightWords.reject_163

private theorem reject_join_15_16 {s n : Nat}
    (member : (s, n) ∈ positions_15_16) :
    ¬ PairedFactor (ReadWindow code 15 16 0) s n := by
  simp only [positions_15_16, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_15_16_31_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_15_16_44_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_15_16_45_18

private theorem reject_row_15 {b : Fin 17} {s n : Nat}
    (member : (s, n) ∈ row_15 b) :
    ¬ PairedFactor (ReadWindow code 15 b 0) s n := by
  unfold row_15 at member
  by_cases h2 : b = 2
  · rw [if_pos h2] at member
    subst b; exact reject_join_15_2 member
  rw [if_neg h2] at member
  by_cases h6 : b = 6
  · rw [if_pos h6] at member
    subst b; exact reject_join_15_6 member
  rw [if_neg h6] at member
  by_cases h10 : b = 10
  · rw [if_pos h10] at member
    subst b; exact reject_join_15_10 member
  rw [if_neg h10] at member
  by_cases h14 : b = 14
  · rw [if_pos h14] at member
    subst b; exact reject_join_15_14 member
  rw [if_neg h14] at member
  by_cases h16 : b = 16
  · rw [if_pos h16] at member
    subst b; exact reject_join_15_16 member
  rw [if_neg h16] at member
  exact False.elim (List.not_mem_nil member)

private theorem reject_16_0_25_16 :
    ¬ PairedFactor (ReadWindow code 16 0 0) 25 16 :=
  reduceResidual match_16_0_25_16 WeightWords.reject_164

private theorem reject_16_0_45_24 :
    ¬ PairedFactor (ReadWindow code 16 0 0) 45 24 :=
  reduceResidual match_16_0_45_24 WeightWords.reject_165

private theorem reject_16_0_46_24 :
    ¬ PairedFactor (ReadWindow code 16 0 0) 46 24 :=
  reduceResidual match_16_0_46_24 WeightWords.reject_166

private theorem reject_16_0_47_24 :
    ¬ PairedFactor (ReadWindow code 16 0 0) 47 24 :=
  reduceResidual match_16_0_47_24 WeightWords.reject_167

private theorem reject_16_0_50_22 :
    ¬ PairedFactor (ReadWindow code 16 0 0) 50 22 :=
  reduceResidual match_16_0_50_22 WeightWords.reject_168

private theorem reject_16_0_51_22 :
    ¬ PairedFactor (ReadWindow code 16 0 0) 51 22 :=
  reduceResidual match_16_0_51_22 WeightWords.reject_169

private theorem reject_16_0_68_20 :
    ¬ PairedFactor (ReadWindow code 16 0 0) 68 20 :=
  reduceResidual match_16_0_68_20 WeightWords.reject_170

private theorem reject_16_0_75_16 :
    ¬ PairedFactor (ReadWindow code 16 0 0) 75 16 :=
  reduceResidual match_16_0_75_16 WeightWords.reject_171

private theorem reject_16_0_77_16 :
    ¬ PairedFactor (ReadWindow code 16 0 0) 77 16 :=
  reduceResidual match_16_0_77_16 WeightWords.reject_172

private theorem reject_16_0_132_18 :
    ¬ PairedFactor (ReadWindow code 16 0 0) 132 18 :=
  reduceResidual match_16_0_132_18 WeightWords.reject_173

private theorem reject_16_0_183_18 :
    ¬ PairedFactor (ReadWindow code 16 0 0) 183 18 :=
  reduceResidual match_16_0_183_18 WeightWords.reject_174

private theorem reject_16_0_197_16 :
    ¬ PairedFactor (ReadWindow code 16 0 0) 197 16 :=
  reduceResidual match_16_0_197_16 WeightWords.reject_175

private theorem reject_16_0_249_18 :
    ¬ PairedFactor (ReadWindow code 16 0 0) 249 18 :=
  reduceResidual match_16_0_249_18 WeightWords.reject_176

private theorem reject_16_0_250_18 :
    ¬ PairedFactor (ReadWindow code 16 0 0) 250 18 :=
  reduceResidual match_16_0_250_18 WeightWords.reject_177

private theorem reject_join_16_0 {s n : Nat}
    (member : (s, n) ∈ positions_16_0) :
    ¬ PairedFactor (ReadWindow code 16 0 0) s n := by
  simp only [positions_16_0, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same | same | same | same | same | same | same | same
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_16_0_25_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_16_0_45_24
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_16_0_46_24
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_16_0_47_24
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_16_0_50_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_16_0_51_22
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_16_0_68_20
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_16_0_75_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_16_0_77_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_16_0_132_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_16_0_183_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_16_0_197_16
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_16_0_249_18
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact reject_16_0_250_18

private theorem reject_16_6_255_16 :
    ¬ PairedFactor (ReadWindow code 16 6 0) 255 16 :=
  reduceResidual match_16_6_255_16 WeightWords.reject_29

private theorem reject_join_16_6 {s n : Nat}
    (member : (s, n) ∈ positions_16_6) :
    ¬ PairedFactor (ReadWindow code 16 6 0) s n := by
  simp only [positions_16_6, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_16_6_255_16

private theorem reject_16_11_249_18 :
    ¬ PairedFactor (ReadWindow code 16 11 0) 249 18 :=
  reduceResidual match_16_11_249_18 WeightWords.reject_178

private theorem reject_join_16_11 {s n : Nat}
    (member : (s, n) ∈ positions_16_11) :
    ¬ PairedFactor (ReadWindow code 16 11 0) s n := by
  simp only [positions_16_11, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj member
  exact reject_16_11_249_18

private theorem reject_row_16 {b : Fin 17} {s n : Nat}
    (member : (s, n) ∈ row_16 b) :
    ¬ PairedFactor (ReadWindow code 16 b 0) s n := by
  unfold row_16 at member
  by_cases h0 : b = 0
  · rw [if_pos h0] at member
    subst b; exact reject_join_16_0 member
  rw [if_neg h0] at member
  by_cases h6 : b = 6
  · rw [if_pos h6] at member
    subst b; exact reject_join_16_6 member
  rw [if_neg h6] at member
  by_cases h11 : b = 11
  · rw [if_pos h11] at member
    subst b; exact reject_join_16_11 member
  rw [if_neg h11] at member
  exact False.elim (List.not_mem_nil member)

/-- Every flagged position has a checked residual-word rejection. -/
theorem flag_reject_weighted {a b : Fin 17} {s n : Nat}
    (hit : flag a b s n = true) :
    ¬ PairedFactor (ReadWindow code a b 0) s n := by
  have member := List.contains_iff_mem.mp hit
  change (s, n) ∈ positions a b at member
  unfold positions at member
  by_cases h0 : a = 0
  · rw [if_pos h0] at member
    subst a; exact reject_row_0 member
  rw [if_neg h0] at member
  by_cases h1 : a = 1
  · rw [if_pos h1] at member
    subst a; exact reject_row_1 member
  rw [if_neg h1] at member
  by_cases h2 : a = 2
  · rw [if_pos h2] at member
    subst a; exact reject_row_2 member
  rw [if_neg h2] at member
  by_cases h3 : a = 3
  · rw [if_pos h3] at member
    subst a; exact reject_row_3 member
  rw [if_neg h3] at member
  by_cases h4 : a = 4
  · rw [if_pos h4] at member
    subst a; exact reject_row_4 member
  rw [if_neg h4] at member
  by_cases h5 : a = 5
  · rw [if_pos h5] at member
    subst a; exact reject_row_5 member
  rw [if_neg h5] at member
  by_cases h6 : a = 6
  · rw [if_pos h6] at member
    subst a; exact reject_row_6 member
  rw [if_neg h6] at member
  by_cases h7 : a = 7
  · rw [if_pos h7] at member
    subst a; exact reject_row_7 member
  rw [if_neg h7] at member
  by_cases h8 : a = 8
  · rw [if_pos h8] at member
    subst a; exact reject_row_8 member
  rw [if_neg h8] at member
  by_cases h9 : a = 9
  · rw [if_pos h9] at member
    subst a; exact reject_row_9 member
  rw [if_neg h9] at member
  by_cases h10 : a = 10
  · rw [if_pos h10] at member
    subst a; exact reject_row_10 member
  rw [if_neg h10] at member
  by_cases h11 : a = 11
  · rw [if_pos h11] at member
    subst a; exact reject_row_11 member
  rw [if_neg h11] at member
  by_cases h12 : a = 12
  · rw [if_pos h12] at member
    subst a; exact reject_row_12 member
  rw [if_neg h12] at member
  by_cases h13 : a = 13
  · rw [if_pos h13] at member
    subst a; exact reject_row_13 member
  rw [if_neg h13] at member
  by_cases h14 : a = 14
  · rw [if_pos h14] at member
    subst a; exact reject_row_14 member
  rw [if_neg h14] at member
  by_cases h15 : a = 15
  · rw [if_pos h15] at member
    subst a; exact reject_row_15 member
  rw [if_neg h15] at member
  by_cases h16 : a = 16
  · rw [if_pos h16] at member
    subst a; exact reject_row_16 member
  rw [if_neg h16] at member
  exact False.elim (List.not_mem_nil member)

#print axioms flag_reject_weighted
end Tangrams.Exceptional
