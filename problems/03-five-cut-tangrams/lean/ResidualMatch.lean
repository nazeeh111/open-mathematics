import Window17Data

namespace Tangrams.Exceptional

open Upper ConcreteWindow17

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def windowMatches (a b : Fin 17) (s n : Nat) (stream : Nat → Nat) : Bool :=
  (List.range n).all (fun j => stream j == ReadWindow code a b 0 (s+j))

theorem match_0_1_133_20 :
    windowMatches 0 1 133 20 (fun j => ([1, 0, 4, 3, 1, 3, 0, 3, 2, 4, 3, 0, 3, 4, 1, 0, 2, 4, 1, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_0_1_147_16 :
    windowMatches 0 1 147 16 (fun j => ([1, 0, 2, 4, 1, 3, 1, 4, 1, 2, 1, 4, 3, 1, 4, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_0_1_148_24 :
    windowMatches 0 1 148 24 (fun j => ([0, 2, 4, 1, 3, 1, 4, 1, 2, 1, 4, 3, 1, 4, 0, 2, 4, 1, 0, 1, 4, 1, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_0_1_151_16 :
    windowMatches 0 1 151 16 (fun j => ([1, 3, 1, 4, 1, 2, 1, 4, 3, 1, 4, 0, 2, 4, 1, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_0_1_152_16 :
    windowMatches 0 1 152 16 (fun j => ([3, 1, 4, 1, 2, 1, 4, 3, 1, 4, 0, 2, 4, 1, 0, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_0_1_198_22 :
    windowMatches 0 1 198 22 (fun j => ([3, 4, 1, 0, 1, 4, 2, 4, 1, 0, 1, 3, 0, 2, 1, 4, 1, 2, 1, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_0_1_199_22 :
    windowMatches 0 1 199 22 (fun j => ([4, 1, 0, 1, 4, 2, 4, 1, 0, 1, 3, 0, 2, 1, 4, 1, 2, 1, 0, 2, 1, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_0_1_209_18 :
    windowMatches 0 1 209 18 (fun j => ([3, 0, 2, 1, 4, 1, 2, 1, 0, 2, 1, 3, 1, 0, 4, 1, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_0_9_255_24 :
    windowMatches 0 9 255 24 (fun j => ([4, 0, 1, 2, 3, 4, 0, 2, 1, 4, 2, 4, 0, 2, 4, 1, 4, 3, 2, 1, 4, 2, 4, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_1_2_8_18 :
    windowMatches 1 2 8 18 (fun j => ([4, 2, 4, 0, 4, 2, 4, 3, 0, 2, 4, 1, 2, 4, 2, 3, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_1_2_13_26 :
    windowMatches 1 2 13 26 (fun j => ([2, 4, 3, 0, 2, 4, 1, 2, 4, 2, 3, 1, 2, 4, 3, 0, 1, 2, 4, 2, 3, 0, 4, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_1_2_14_24 :
    windowMatches 1 2 14 24 (fun j => ([4, 3, 0, 2, 4, 1, 2, 4, 2, 3, 1, 2, 4, 3, 0, 1, 2, 4, 2, 3, 0, 4, 0, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_1_2_67_24 :
    windowMatches 1 2 67 24 (fun j => ([4, 1, 2, 4, 3, 4, 2, 4, 0, 4, 2, 4, 1, 4, 2, 3, 2, 4, 0, 4, 3, 4, 2, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_1_2_117_20 :
    windowMatches 1 2 117 20 (fun j => ([3, 0, 3, 1, 2, 3, 2, 4, 3, 2, 3, 0, 1, 3, 1, 4, 3, 2, 3, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_1_2_130_18 :
    windowMatches 1 2 130 18 (fun j => ([3, 1, 4, 3, 2, 3, 1, 4, 0, 4, 3, 4, 0, 4, 2, 0, 4, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_1_2_134_16 :
    windowMatches 1 2 134 16 (fun j => ([2, 3, 1, 4, 0, 4, 3, 4, 0, 4, 2, 0, 4, 0, 1, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_1_2_242_34 :
    windowMatches 1 2 242 34 (fun j => ([2, 0, 3, 1, 0, 1, 2, 4, 3, 1, 3, 2, 3, 1, 0, 1, 2, 3, 4, 0, 2, 1, 4, 0, 1, 4, 3, 1, 3, 2, 3, 1, 0, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_1_2_243_34 :
    windowMatches 1 2 243 34 (fun j => ([0, 3, 1, 0, 1, 2, 4, 3, 1, 3, 2, 3, 1, 0, 1, 2, 3, 4, 0, 2, 1, 4, 0, 1, 4, 3, 1, 3, 2, 3, 1, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_1_2_245_26 :
    windowMatches 1 2 245 26 (fun j => ([1, 0, 1, 2, 4, 3, 1, 3, 2, 3, 1, 0, 1, 2, 3, 4, 0, 2, 1, 4, 0, 1, 4, 3, 1, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_1_4_252_30 :
    windowMatches 1 4 252 30 (fun j => ([3, 2, 3, 1, 0, 1, 2, 3, 4, 0, 2, 1, 0, 2, 4, 2, 0, 2, 4, 3, 2, 0, 2, 1, 0, 2, 4, 3, 2, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_1_4_253_28 :
    windowMatches 1 4 253 28 (fun j => ([2, 3, 1, 0, 1, 2, 3, 4, 0, 2, 1, 0, 2, 4, 2, 0, 2, 4, 3, 2, 0, 2, 1, 0, 2, 4, 3, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_1_6_252_20 :
    windowMatches 1 6 252 20 (fun j => ([3, 2, 3, 1, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_1_6_255_18 :
    windowMatches 1 6 255 18 (fun j => ([1, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_1_7_254_20 :
    windowMatches 1 7 254 20 (fun j => ([3, 1, 0, 1, 2, 3, 4, 0, 2, 1, 0, 3, 1, 0, 4, 1, 2, 3, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_2_3_80_18 :
    windowMatches 2 3 80 18 (fun j => ([3, 1, 2, 4, 3, 1, 3, 0, 1, 3, 2, 4, 1, 3, 2, 0, 3, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_2_3_114_20 :
    windowMatches 2 3 114 20 (fun j => ([2, 4, 1, 4, 3, 1, 0, 4, 0, 1, 0, 4, 3, 1, 4, 1, 2, 4, 1, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_2_3_121_18 :
    windowMatches 2 3 121 18 (fun j => ([4, 0, 1, 0, 4, 3, 1, 4, 1, 2, 4, 1, 0, 4, 0, 3, 2, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_2_3_187_22 :
    windowMatches 2 3 187 22 (fun j => ([4, 1, 4, 2, 3, 0, 1, 2, 3, 2, 1, 4, 1, 2, 3, 2, 0, 1, 3, 1, 4, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_2_3_188_22 :
    windowMatches 2 3 188 22 (fun j => ([1, 4, 2, 3, 0, 1, 2, 3, 2, 1, 4, 1, 2, 3, 2, 0, 1, 3, 1, 4, 2, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_2_6_255_16 :
    windowMatches 2 6 255 16 (fun j => ([2, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_3_4_58_20 :
    windowMatches 3 4 58 20 (fun j => ([0, 4, 1, 2, 0, 3, 4, 2, 3, 2, 0, 2, 3, 4, 1, 0, 2, 3, 4, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_3_4_94_20 :
    windowMatches 3 4 94 20 (fun j => ([0, 2, 4, 1, 4, 2, 0, 3, 0, 2, 0, 3, 4, 3, 2, 0, 1, 4, 3, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_3_4_95_18 :
    windowMatches 3 4 95 18 (fun j => ([2, 4, 1, 4, 2, 0, 3, 0, 2, 0, 3, 4, 3, 2, 0, 1, 4, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_3_4_155_16 :
    windowMatches 3 4 155 16 (fun j => ([1, 0, 4, 0, 3, 4, 2, 3, 0, 4, 3, 2, 1, 0, 4, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_3_4_161_18 :
    windowMatches 3 4 161 18 (fun j => ([2, 3, 0, 4, 3, 2, 1, 0, 4, 3, 1, 0, 1, 3, 2, 1, 2, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_3_4_173_18 :
    windowMatches 3 4 173 18 (fun j => ([1, 3, 2, 1, 2, 0, 4, 1, 4, 2, 1, 4, 0, 3, 2, 0, 4, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_3_4_174_18 :
    windowMatches 3 4 174 18 (fun j => ([3, 2, 1, 2, 0, 4, 1, 4, 2, 1, 4, 0, 3, 2, 0, 4, 0, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_3_6_255_16 :
    windowMatches 3 6 255 16 (fun j => ([2, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_4_5_1_28 :
    windowMatches 4 5 1 28 (fun j => ([1, 2, 3, 4, 0, 2, 1, 0, 2, 4, 2, 0, 2, 4, 3, 2, 0, 2, 1, 0, 2, 4, 3, 2, 3, 1, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_4_5_2_28 :
    windowMatches 4 5 2 28 (fun j => ([2, 3, 4, 0, 2, 1, 0, 2, 4, 2, 0, 2, 4, 3, 2, 0, 2, 1, 0, 2, 4, 3, 2, 3, 1, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_4_5_11_24 :
    windowMatches 4 5 11 24 (fun j => ([2, 0, 2, 4, 3, 2, 0, 2, 1, 0, 2, 4, 3, 2, 3, 1, 0, 2, 1, 4, 3, 4, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_4_5_12_24 :
    windowMatches 4 5 12 24 (fun j => ([0, 2, 4, 3, 2, 0, 2, 1, 0, 2, 4, 3, 2, 3, 1, 0, 2, 1, 4, 3, 4, 2, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_4_5_102_16 :
    windowMatches 4 5 102 16 (fun j => ([3, 1, 0, 3, 4, 0, 3, 2, 3, 4, 1, 0, 4, 0, 2, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_4_5_120_20 :
    windowMatches 4 5 120 20 (fun j => ([0, 1, 3, 4, 1, 0, 3, 2, 1, 4, 0, 3, 4, 0, 1, 0, 3, 4, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_4_5_129_18 :
    windowMatches 4 5 129 18 (fun j => ([4, 0, 3, 4, 0, 1, 0, 3, 4, 0, 2, 1, 3, 4, 3, 0, 2, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_4_5_130_18 :
    windowMatches 4 5 130 18 (fun j => ([0, 3, 4, 0, 1, 0, 3, 4, 0, 2, 1, 3, 4, 3, 0, 2, 0, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_4_6_255_16 :
    windowMatches 4 6 255 16 (fun j => ([2, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_5_6_10_20 :
    windowMatches 5 6 10 20 (fun j => ([0, 4, 3, 0, 1, 0, 2, 4, 0, 4, 3, 4, 1, 3, 0, 2, 1, 0, 1, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_5_6_44_20 :
    windowMatches 5 6 44 20 (fun j => ([3, 2, 1, 4, 0, 3, 4, 3, 1, 4, 0, 3, 2, 3, 0, 1, 4, 1, 3, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_5_6_73_16 :
    windowMatches 5 6 73 16 (fun j => ([2, 4, 0, 4, 2, 3, 4, 0, 1, 3, 1, 0, 1, 4, 0, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_5_6_74_16 :
    windowMatches 5 6 74 16 (fun j => ([4, 0, 4, 2, 3, 4, 0, 1, 3, 1, 0, 1, 4, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_5_6_78_18 :
    windowMatches 5 6 78 18 (fun j => ([3, 4, 0, 1, 3, 1, 0, 1, 4, 0, 1, 2, 1, 4, 0, 4, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_5_6_79_18 :
    windowMatches 5 6 79 18 (fun j => ([4, 0, 1, 3, 1, 0, 1, 4, 0, 1, 2, 1, 4, 0, 4, 1, 2, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_5_6_120_18 :
    windowMatches 5 6 120 18 (fun j => ([0, 1, 4, 3, 2, 0, 4, 2, 4, 3, 4, 2, 4, 0, 4, 1, 2, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_5_6_121_16 :
    windowMatches 5 6 121 16 (fun j => ([1, 4, 3, 2, 0, 4, 2, 4, 3, 4, 2, 4, 0, 4, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_5_6_136_20 :
    windowMatches 5 6 136 20 (fun j => ([2, 0, 2, 4, 3, 2, 1, 0, 3, 0, 2, 0, 3, 1, 4, 2, 4, 3, 2, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_5_6_160_22 :
    windowMatches 5 6 160 22 (fun j => ([4, 3, 0, 3, 4, 2, 1, 4, 1, 3, 1, 4, 1, 0, 4, 1, 4, 3, 4, 2, 1, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_5_6_161_20 :
    windowMatches 5 6 161 20 (fun j => ([3, 0, 3, 4, 2, 1, 4, 1, 3, 1, 4, 1, 0, 4, 1, 4, 3, 4, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_5_6_198_16 :
    windowMatches 5 6 198 16 (fun j => ([4, 3, 0, 3, 1, 3, 0, 2, 4, 0, 2, 1, 3, 2, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_5_6_201_24 :
    windowMatches 5 6 201 24 (fun j => ([3, 1, 3, 0, 2, 4, 0, 2, 1, 3, 2, 0, 2, 1, 3, 1, 2, 4, 3, 1, 2, 1, 3, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_5_6_255_16 :
    windowMatches 5 6 255 16 (fun j => ([2, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_6_7_7_16 :
    windowMatches 6 7 7 16 (fun j => ([1, 0, 1, 4, 1, 0, 2, 3, 1, 2, 0, 4, 1, 0, 1, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_6_7_32_18 :
    windowMatches 6 7 32 18 (fun j => ([1, 0, 1, 4, 3, 0, 2, 0, 1, 3, 1, 0, 1, 3, 4, 3, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_6_7_61_16 :
    windowMatches 6 7 61 16 (fun j => ([1, 3, 0, 3, 4, 1, 3, 1, 2, 1, 3, 1, 0, 1, 2, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_6_7_62_16 :
    windowMatches 6 7 62 16 (fun j => ([3, 0, 3, 4, 1, 3, 1, 2, 1, 3, 1, 0, 1, 2, 4, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_6_7_64_20 :
    windowMatches 6 7 64 20 (fun j => ([3, 4, 1, 3, 1, 2, 1, 3, 1, 0, 1, 2, 4, 1, 2, 0, 3, 1, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_6_7_86_22 :
    windowMatches 6 7 86 22 (fun j => ([2, 4, 1, 3, 2, 1, 2, 4, 2, 0, 1, 3, 4, 2, 3, 2, 1, 3, 2, 4, 2, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_6_7_89_22 :
    windowMatches 6 7 89 22 (fun j => ([3, 2, 1, 2, 4, 2, 0, 1, 3, 4, 2, 3, 2, 1, 3, 2, 4, 2, 0, 4, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_6_7_90_22 :
    windowMatches 6 7 90 22 (fun j => ([2, 1, 2, 4, 2, 0, 1, 3, 4, 2, 3, 2, 1, 3, 2, 4, 2, 0, 4, 1, 2, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_6_7_152_16 :
    windowMatches 6 7 152 16 (fun j => ([4, 0, 1, 4, 1, 2, 3, 1, 2, 1, 0, 2, 1, 3, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_6_7_153_16 :
    windowMatches 6 7 153 16 (fun j => ([0, 1, 4, 1, 2, 3, 1, 2, 1, 0, 2, 1, 3, 1, 2, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_6_7_212_16 :
    windowMatches 6 7 212 16 (fun j => ([4, 0, 4, 3, 4, 2, 4, 3, 4, 0, 1, 3, 4, 3, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_7_6_255_16 :
    windowMatches 7 6 255 16 (fun j => ([2, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_7_8_4_18 :
    windowMatches 7 8 4 18 (fun j => ([4, 0, 2, 1, 0, 3, 1, 0, 4, 1, 2, 3, 1, 2, 1, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_7_8_24_20 :
    windowMatches 7 8 24 20 (fun j => ([1, 2, 4, 0, 1, 3, 1, 4, 1, 0, 2, 4, 0, 1, 0, 4, 0, 3, 1, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_7_8_25_20 :
    windowMatches 7 8 25 20 (fun j => ([2, 4, 0, 1, 3, 1, 4, 1, 0, 2, 4, 0, 1, 0, 4, 0, 3, 1, 0, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_7_8_89_22 :
    windowMatches 7 8 89 22 (fun j => ([2, 3, 0, 3, 1, 3, 2, 0, 1, 4, 2, 0, 1, 2, 3, 1, 2, 0, 1, 2, 1, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_7_8_97_20 :
    windowMatches 7 8 97 20 (fun j => ([1, 4, 2, 0, 1, 2, 3, 1, 2, 0, 1, 2, 1, 4, 1, 2, 3, 4, 2, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_7_8_98_20 :
    windowMatches 7 8 98 20 (fun j => ([4, 2, 0, 1, 2, 3, 1, 2, 0, 1, 2, 1, 4, 1, 2, 3, 4, 2, 4, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_7_8_130_20 :
    windowMatches 7 8 130 20 (fun j => ([0, 3, 4, 2, 1, 3, 1, 4, 1, 3, 0, 2, 3, 4, 2, 4, 1, 4, 2, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_7_8_144_20 :
    windowMatches 7 8 144 20 (fun j => ([2, 4, 1, 4, 2, 4, 3, 2, 0, 4, 0, 2, 1, 4, 2, 4, 0, 2, 3, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_7_8_165_18 :
    windowMatches 7 8 165 18 (fun j => ([0, 4, 2, 4, 1, 4, 2, 0, 1, 2, 4, 1, 4, 3, 2, 1, 4, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_7_8_179_16 :
    windowMatches 7 8 179 16 (fun j => ([2, 1, 4, 3, 1, 3, 0, 4, 1, 4, 2, 1, 3, 4, 3, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_7_8_183_16 :
    windowMatches 7 8 183 16 (fun j => ([1, 3, 0, 4, 1, 4, 2, 1, 3, 4, 3, 0, 2, 1, 4, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_7_8_185_18 :
    windowMatches 7 8 185 18 (fun j => ([0, 4, 1, 4, 2, 1, 3, 4, 3, 0, 2, 1, 4, 3, 2, 1, 3, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_7_8_186_18 :
    windowMatches 7 8 186 18 (fun j => ([4, 1, 4, 2, 1, 3, 4, 3, 0, 2, 1, 4, 3, 2, 1, 3, 2, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_7_8_207_16 :
    windowMatches 7 8 207 16 (fun j => ([0, 3, 1, 4, 3, 4, 2, 1, 0, 3, 0, 1, 0, 3, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_7_8_208_16 :
    windowMatches 7 8 208 16 (fun j => ([3, 1, 4, 3, 4, 2, 1, 0, 3, 0, 1, 0, 3, 2, 1, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_7_8_230_22 :
    windowMatches 7 8 230 22 (fun j => ([3, 2, 4, 2, 3, 1, 2, 3, 4, 3, 1, 0, 3, 1, 2, 4, 2, 3, 4, 2, 1, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_7_8_231_22 :
    windowMatches 7 8 231 22 (fun j => ([2, 4, 2, 3, 1, 2, 3, 4, 3, 1, 0, 3, 1, 2, 4, 2, 3, 4, 2, 1, 0, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_8_6_255_16 :
    windowMatches 8 6 255 16 (fun j => ([2, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_8_9_7_20 :
    windowMatches 8 9 7 20 (fun j => ([1, 4, 1, 0, 1, 3, 4, 1, 2, 1, 4, 0, 1, 4, 1, 2, 4, 1, 4, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_8_9_59_18 :
    windowMatches 8 9 59 18 (fun j => ([1, 4, 0, 1, 2, 1, 3, 0, 2, 4, 1, 2, 1, 0, 1, 2, 3, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_8_9_60_18 :
    windowMatches 8 9 60 18 (fun j => ([4, 0, 1, 2, 1, 3, 0, 2, 4, 1, 2, 1, 0, 1, 2, 3, 0, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_8_9_67_24 :
    windowMatches 8 9 67 24 (fun j => ([2, 4, 1, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 2, 3, 4, 1, 0, 3, 2, 3, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_8_9_69_24 :
    windowMatches 8 9 69 24 (fun j => ([1, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 2, 3, 4, 1, 0, 3, 2, 3, 1, 4, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_8_9_72_20 :
    windowMatches 8 9 72 20 (fun j => ([0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 2, 3, 4, 1, 0, 3, 2, 3, 1, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_8_9_110_16 :
    windowMatches 8 9 110 16 (fun j => ([1, 4, 1, 0, 4, 1, 3, 2, 0, 3, 4, 3, 2, 4, 1, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_8_9_111_16 :
    windowMatches 8 9 111 16 (fun j => ([4, 1, 0, 4, 1, 3, 2, 0, 3, 4, 3, 2, 4, 1, 3, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_8_9_132_16 :
    windowMatches 8 9 132 16 (fun j => ([4, 2, 3, 2, 1, 0, 3, 1, 3, 4, 3, 1, 3, 0, 3, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_8_9_133_16 :
    windowMatches 8 9 133 16 (fun j => ([2, 3, 2, 1, 0, 3, 1, 3, 4, 3, 1, 3, 0, 3, 1, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_8_9_134_18 :
    windowMatches 8 9 134 18 (fun j => ([3, 2, 1, 0, 3, 1, 3, 4, 3, 1, 3, 0, 3, 1, 4, 1, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_8_9_135_20 :
    windowMatches 8 9 135 20 (fun j => ([2, 1, 0, 3, 1, 3, 4, 3, 1, 3, 0, 3, 1, 4, 1, 2, 1, 0, 3, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_8_9_142_20 :
    windowMatches 8 9 142 20 (fun j => ([3, 1, 3, 0, 3, 1, 4, 1, 2, 1, 0, 3, 0, 1, 4, 1, 3, 0, 3, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_8_9_216_16 :
    windowMatches 8 9 216 16 (fun j => ([4, 2, 3, 1, 2, 3, 0, 4, 0, 3, 0, 4, 1, 0, 4, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_8_9_217_16 :
    windowMatches 8 9 217 16 (fun j => ([2, 3, 1, 2, 3, 0, 4, 0, 3, 0, 4, 1, 0, 4, 3, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_8_9_227_20 :
    windowMatches 8 9 227 20 (fun j => ([4, 1, 0, 4, 3, 4, 2, 1, 4, 0, 4, 3, 1, 0, 1, 4, 1, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_0_241_18 :
    windowMatches 9 0 241 18 (fun j => ([1, 0, 3, 0, 4, 0, 1, 2, 0, 1, 0, 4, 1, 3, 1, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_1_241_18 :
    windowMatches 9 1 241 18 (fun j => ([1, 0, 3, 0, 4, 0, 1, 2, 0, 1, 0, 4, 1, 3, 1, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_2_241_18 :
    windowMatches 9 2 241 18 (fun j => ([1, 0, 3, 0, 4, 0, 1, 2, 0, 1, 0, 4, 1, 3, 1, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_3_241_18 :
    windowMatches 9 3 241 18 (fun j => ([1, 0, 3, 0, 4, 0, 1, 2, 0, 1, 0, 4, 1, 3, 1, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_4_241_18 :
    windowMatches 9 4 241 18 (fun j => ([1, 0, 3, 0, 4, 0, 1, 2, 0, 1, 0, 4, 1, 3, 1, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_5_241_18 :
    windowMatches 9 5 241 18 (fun j => ([1, 0, 3, 0, 4, 0, 1, 2, 0, 1, 0, 4, 1, 3, 1, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_6_241_18 :
    windowMatches 9 6 241 18 (fun j => ([1, 0, 3, 0, 4, 0, 1, 2, 0, 1, 0, 4, 1, 3, 1, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_6_255_18 :
    windowMatches 9 6 255 18 (fun j => ([1, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_7_241_18 :
    windowMatches 9 7 241 18 (fun j => ([1, 0, 3, 0, 4, 0, 1, 2, 0, 1, 0, 4, 1, 3, 1, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_7_254_20 :
    windowMatches 9 7 254 20 (fun j => ([3, 1, 0, 1, 2, 3, 4, 0, 2, 1, 0, 3, 1, 0, 4, 1, 2, 3, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_8_241_18 :
    windowMatches 9 8 241 18 (fun j => ([1, 0, 3, 0, 4, 0, 1, 2, 0, 1, 0, 4, 1, 3, 1, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_10_1_20 :
    windowMatches 9 10 1 20 (fun j => ([1, 2, 3, 4, 0, 2, 1, 4, 2, 4, 0, 2, 4, 1, 4, 3, 2, 1, 4, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_10_35_20 :
    windowMatches 9 10 35 20 (fun j => ([1, 4, 3, 2, 0, 3, 4, 0, 1, 3, 0, 3, 2, 4, 3, 1, 4, 3, 0, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_10_47_20 :
    windowMatches 9 10 47 20 (fun j => ([2, 4, 3, 1, 4, 3, 0, 1, 3, 4, 2, 0, 1, 0, 3, 4, 3, 0, 1, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_10_106_18 :
    windowMatches 9 10 106 18 (fun j => ([1, 3, 0, 2, 3, 0, 3, 4, 3, 1, 0, 2, 1, 3, 1, 0, 4, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_10_166_20 :
    windowMatches 9 10 166 20 (fun j => ([3, 1, 2, 1, 3, 0, 4, 3, 4, 1, 4, 3, 4, 2, 3, 4, 1, 3, 0, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_10_167_22 :
    windowMatches 9 10 167 22 (fun j => ([1, 2, 1, 3, 0, 4, 3, 4, 1, 4, 3, 4, 2, 3, 4, 1, 3, 0, 4, 0, 3, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_10_168_22 :
    windowMatches 9 10 168 22 (fun j => ([2, 1, 3, 0, 4, 3, 4, 1, 4, 3, 4, 2, 3, 4, 1, 3, 0, 4, 0, 3, 0, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_10_169_22 :
    windowMatches 9 10 169 22 (fun j => ([1, 3, 0, 4, 3, 4, 1, 4, 3, 4, 2, 3, 4, 1, 3, 0, 4, 0, 3, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_10_194_24 :
    windowMatches 9 10 194 24 (fun j => ([1, 4, 1, 2, 1, 3, 0, 2, 1, 4, 3, 1, 4, 1, 2, 3, 4, 3, 1, 3, 0, 3, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_10_241_18 :
    windowMatches 9 10 241 18 (fun j => ([1, 0, 3, 0, 4, 0, 1, 2, 0, 1, 0, 4, 1, 3, 1, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_11_241_18 :
    windowMatches 9 11 241 18 (fun j => ([1, 0, 3, 0, 4, 0, 1, 2, 0, 1, 0, 4, 1, 3, 1, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_12_241_18 :
    windowMatches 9 12 241 18 (fun j => ([1, 0, 3, 0, 4, 0, 1, 2, 0, 1, 0, 4, 1, 3, 1, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_13_241_18 :
    windowMatches 9 13 241 18 (fun j => ([1, 0, 3, 0, 4, 0, 1, 2, 0, 1, 0, 4, 1, 3, 1, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_14_241_18 :
    windowMatches 9 14 241 18 (fun j => ([1, 0, 3, 0, 4, 0, 1, 2, 0, 1, 0, 4, 1, 3, 1, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_15_241_18 :
    windowMatches 9 15 241 18 (fun j => ([1, 0, 3, 0, 4, 0, 1, 2, 0, 1, 0, 4, 1, 3, 1, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_9_16_241_18 :
    windowMatches 9 16 241 18 (fun j => ([1, 0, 3, 0, 4, 0, 1, 2, 0, 1, 0, 4, 1, 3, 1, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_10_6_255_16 :
    windowMatches 10 6 255 16 (fun j => ([2, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_10_11_202_18 :
    windowMatches 10 11 202 18 (fun j => ([0, 2, 4, 0, 3, 4, 2, 4, 1, 4, 2, 3, 0, 4, 0, 2, 4, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_10_11_211_24 :
    windowMatches 10 11 211 24 (fun j => ([4, 2, 3, 0, 4, 0, 2, 4, 1, 4, 0, 1, 3, 2, 4, 2, 3, 1, 3, 2, 4, 2, 0, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_0_247_16 :
    windowMatches 11 0 247 16 (fun j => ([1, 4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_0_248_16 :
    windowMatches 11 0 248 16 (fun j => ([4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_1_247_16 :
    windowMatches 11 1 247 16 (fun j => ([1, 4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_1_248_16 :
    windowMatches 11 1 248 16 (fun j => ([4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_2_247_16 :
    windowMatches 11 2 247 16 (fun j => ([1, 4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_2_248_16 :
    windowMatches 11 2 248 16 (fun j => ([4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_3_247_16 :
    windowMatches 11 3 247 16 (fun j => ([1, 4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_3_248_16 :
    windowMatches 11 3 248 16 (fun j => ([4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_4_247_16 :
    windowMatches 11 4 247 16 (fun j => ([1, 4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_4_248_16 :
    windowMatches 11 4 248 16 (fun j => ([4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_4_253_18 :
    windowMatches 11 4 253 18 (fun j => ([3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1, 0, 2, 4, 2, 0, 2, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_5_247_16 :
    windowMatches 11 5 247 16 (fun j => ([1, 4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_5_248_16 :
    windowMatches 11 5 248 16 (fun j => ([4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_6_247_16 :
    windowMatches 11 6 247 16 (fun j => ([1, 4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_6_248_16 :
    windowMatches 11 6 248 16 (fun j => ([4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_6_255_16 :
    windowMatches 11 6 255 16 (fun j => ([2, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_7_247_16 :
    windowMatches 11 7 247 16 (fun j => ([1, 4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_7_248_16 :
    windowMatches 11 7 248 16 (fun j => ([4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_8_247_16 :
    windowMatches 11 8 247 16 (fun j => ([1, 4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_8_248_16 :
    windowMatches 11 8 248 16 (fun j => ([4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_9_247_16 :
    windowMatches 11 9 247 16 (fun j => ([1, 4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_9_248_16 :
    windowMatches 11 9 248 16 (fun j => ([4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_10_247_16 :
    windowMatches 11 10 247 16 (fun j => ([1, 4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_10_248_16 :
    windowMatches 11 10 248 16 (fun j => ([4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_97_18 :
    windowMatches 11 12 97 18 (fun j => ([2, 1, 4, 0, 3, 4, 3, 2, 0, 3, 4, 0, 3, 0, 1, 3, 4, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_126_20 :
    windowMatches 11 12 126 20 (fun j => ([3, 1, 0, 2, 3, 0, 4, 2, 0, 2, 3, 0, 4, 1, 0, 2, 3, 4, 0, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_127_20 :
    windowMatches 11 12 127 20 (fun j => ([1, 0, 2, 3, 0, 4, 2, 0, 2, 3, 0, 4, 1, 0, 2, 3, 4, 0, 4, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_128_20 :
    windowMatches 11 12 128 20 (fun j => ([0, 2, 3, 0, 4, 2, 0, 2, 3, 0, 4, 1, 0, 2, 3, 4, 0, 4, 3, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_129_22 :
    windowMatches 11 12 129 22 (fun j => ([2, 3, 0, 4, 2, 0, 2, 3, 0, 4, 1, 0, 2, 3, 4, 0, 4, 3, 1, 4, 0, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_139_16 :
    windowMatches 11 12 139 16 (fun j => ([1, 0, 2, 3, 4, 0, 4, 3, 1, 4, 0, 4, 2, 4, 0, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_140_16 :
    windowMatches 11 12 140 16 (fun j => ([0, 2, 3, 4, 0, 4, 3, 1, 4, 0, 4, 2, 4, 0, 4, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_141_16 :
    windowMatches 11 12 141 16 (fun j => ([2, 3, 4, 0, 4, 3, 1, 4, 0, 4, 2, 4, 0, 4, 1, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_160_18 :
    windowMatches 11 12 160 18 (fun j => ([3, 0, 2, 4, 3, 0, 2, 1, 2, 3, 4, 2, 3, 2, 1, 3, 2, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_161_16 :
    windowMatches 11 12 161 16 (fun j => ([0, 2, 4, 3, 0, 2, 1, 2, 3, 4, 2, 3, 2, 1, 3, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_165_16 :
    windowMatches 11 12 165 16 (fun j => ([0, 2, 1, 2, 3, 4, 2, 3, 2, 1, 3, 2, 3, 0, 2, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_178_22 :
    windowMatches 11 12 178 22 (fun j => ([0, 2, 4, 0, 2, 0, 1, 0, 4, 3, 2, 4, 1, 4, 0, 2, 4, 1, 0, 1, 4, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_182_20 :
    windowMatches 11 12 182 20 (fun j => ([2, 0, 1, 0, 4, 3, 2, 4, 1, 4, 0, 2, 4, 1, 0, 1, 4, 3, 2, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_183_20 :
    windowMatches 11 12 183 20 (fun j => ([0, 1, 0, 4, 3, 2, 4, 1, 4, 0, 2, 4, 1, 0, 1, 4, 3, 2, 4, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_186_18 :
    windowMatches 11 12 186 18 (fun j => ([4, 3, 2, 4, 1, 4, 0, 2, 4, 1, 0, 1, 4, 3, 2, 4, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_187_18 :
    windowMatches 11 12 187 18 (fun j => ([3, 2, 4, 1, 4, 0, 2, 4, 1, 0, 1, 4, 3, 2, 4, 2, 1, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_211_18 :
    windowMatches 11 12 211 18 (fun j => ([0, 2, 0, 4, 0, 1, 4, 2, 4, 1, 0, 1, 3, 0, 4, 0, 1, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_247_16 :
    windowMatches 11 12 247 16 (fun j => ([1, 4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_12_248_16 :
    windowMatches 11 12 248 16 (fun j => ([4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_13_247_16 :
    windowMatches 11 13 247 16 (fun j => ([1, 4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_13_248_16 :
    windowMatches 11 13 248 16 (fun j => ([4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_14_247_16 :
    windowMatches 11 14 247 16 (fun j => ([1, 4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_14_248_16 :
    windowMatches 11 14 248 16 (fun j => ([4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_15_247_16 :
    windowMatches 11 15 247 16 (fun j => ([1, 4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_15_248_16 :
    windowMatches 11 15 248 16 (fun j => ([4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_16_247_16 :
    windowMatches 11 16 247 16 (fun j => ([1, 4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_11_16_248_16 :
    windowMatches 11 16 248 16 (fun j => ([4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_12_6_255_16 :
    windowMatches 12 6 255 16 (fun j => ([2, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_12_13_14_24 :
    windowMatches 12 13 14 24 (fun j => ([0, 4, 1, 3, 2, 1, 2, 0, 4, 2, 0, 2, 1, 2, 3, 2, 0, 4, 2, 0, 1, 4, 2, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_12_13_15_22 :
    windowMatches 12 13 15 22 (fun j => ([4, 1, 3, 2, 1, 2, 0, 4, 2, 0, 2, 1, 2, 3, 2, 0, 4, 2, 0, 1, 4, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_12_13_92_16 :
    windowMatches 12 13 92 16 (fun j => ([3, 0, 3, 4, 1, 2, 0, 2, 3, 1, 0, 2, 3, 0, 2, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_12_13_106_16 :
    windowMatches 12 13 106 16 (fun j => ([2, 4, 3, 2, 4, 1, 0, 4, 1, 2, 3, 2, 1, 0, 1, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_12_13_149_18 :
    windowMatches 12 13 149 18 (fun j => ([0, 4, 3, 1, 0, 4, 2, 4, 1, 2, 4, 0, 2, 1, 2, 3, 1, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_12_13_178_18 :
    windowMatches 12 13 178 18 (fun j => ([1, 4, 0, 1, 4, 3, 2, 3, 1, 4, 3, 0, 1, 3, 1, 4, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_12_13_223_22 :
    windowMatches 12 13 223 22 (fun j => ([3, 2, 1, 2, 0, 1, 2, 3, 2, 4, 0, 3, 2, 3, 1, 2, 0, 2, 4, 0, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_13_6_254_24 :
    windowMatches 13 6 254 24 (fun j => ([4, 1, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3, 1, 2, 0, 4, 1, 0, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_13_6_255_18 :
    windowMatches 13 6 255 18 (fun j => ([1, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_13_14_10_16 :
    windowMatches 13 14 10 16 (fun j => ([3, 2, 1, 2, 4, 1, 0, 2, 0, 1, 0, 2, 4, 1, 3, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_13_14_13_20 :
    windowMatches 13 14 13 20 (fun j => ([2, 4, 1, 0, 2, 0, 1, 0, 2, 4, 1, 3, 0, 2, 1, 0, 1, 3, 1, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_13_14_14_20 :
    windowMatches 13 14 14 20 (fun j => ([4, 1, 0, 2, 0, 1, 0, 2, 4, 1, 3, 0, 2, 1, 0, 1, 3, 1, 0, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_13_14_38_16 :
    windowMatches 13 14 38 16 (fun j => ([0, 1, 2, 0, 4, 2, 1, 3, 1, 2, 4, 2, 0, 1, 0, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_13_14_130_18 :
    windowMatches 13 14 130 18 (fun j => ([4, 1, 3, 2, 3, 1, 3, 2, 0, 3, 1, 3, 4, 2, 3, 2, 0, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_13_14_183_22 :
    windowMatches 13 14 183 22 (fun j => ([3, 2, 4, 0, 1, 4, 0, 3, 4, 3, 2, 4, 0, 4, 1, 4, 3, 4, 1, 0, 4, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_13_14_186_22 :
    windowMatches 13 14 186 22 (fun j => ([0, 1, 4, 0, 3, 4, 3, 2, 4, 0, 4, 1, 4, 3, 4, 1, 0, 4, 1, 3, 2, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_13_14_194_18 :
    windowMatches 13 14 194 18 (fun j => ([4, 0, 4, 1, 4, 3, 4, 1, 0, 4, 1, 3, 2, 4, 3, 2, 3, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_13_14_214_18 :
    windowMatches 13 14 214 18 (fun j => ([1, 2, 4, 1, 2, 1, 3, 0, 1, 4, 2, 0, 1, 0, 2, 0, 1, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_14_6_254_24 :
    windowMatches 14 6 254 24 (fun j => ([4, 1, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3, 1, 2, 0, 4, 1, 0, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_14_6_255_18 :
    windowMatches 14 6 255 18 (fun j => ([1, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_14_9_253_28 :
    windowMatches 14 9 253 28 (fun j => ([2, 4, 1, 0, 1, 2, 3, 4, 0, 2, 1, 4, 2, 4, 0, 2, 4, 1, 4, 3, 2, 1, 4, 2, 4, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_14_15_70_22 :
    windowMatches 14 15 70 22 (fun j => ([4, 1, 3, 0, 3, 4, 2, 1, 4, 2, 3, 0, 2, 1, 3, 0, 3, 1, 4, 0, 2, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_14_15_142_18 :
    windowMatches 14 15 142 18 (fun j => ([0, 1, 4, 2, 1, 3, 2, 4, 2, 1, 2, 4, 2, 0, 1, 2, 3, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_14_15_144_22 :
    windowMatches 14 15 144 22 (fun j => ([4, 2, 1, 3, 2, 4, 2, 1, 2, 4, 2, 0, 1, 2, 3, 4, 3, 2, 1, 2, 3, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_14_15_204_24 :
    windowMatches 14 15 204 24 (fun j => ([2, 1, 3, 0, 3, 1, 3, 2, 3, 1, 3, 0, 4, 0, 3, 1, 3, 0, 2, 1, 3, 2, 1, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_14_15_227_20 :
    windowMatches 14 15 227 20 (fun j => ([4, 1, 2, 3, 0, 3, 4, 3, 1, 0, 3, 1, 3, 2, 0, 3, 1, 3, 0, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_14_15_229_20 :
    windowMatches 14 15 229 20 (fun j => ([2, 3, 0, 3, 4, 3, 1, 0, 3, 1, 3, 2, 0, 3, 1, 3, 0, 3, 1, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_14_15_230_20 :
    windowMatches 14 15 230 20 (fun j => ([3, 0, 3, 4, 3, 1, 0, 3, 1, 3, 2, 0, 3, 1, 3, 0, 3, 1, 4, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_14_15_231_20 :
    windowMatches 14 15 231 20 (fun j => ([0, 3, 4, 3, 1, 0, 3, 1, 3, 2, 0, 3, 1, 3, 0, 3, 1, 4, 2, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_15_2_248_18 :
    windowMatches 15 2 248 18 (fun j => ([2, 3, 4, 0, 3, 4, 3, 2, 0, 1, 2, 3, 4, 0, 2, 1, 4, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_15_6_255_16 :
    windowMatches 15 6 255 16 (fun j => ([2, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_15_10_248_18 :
    windowMatches 15 10 248 18 (fun j => ([2, 3, 4, 0, 3, 4, 3, 2, 0, 1, 2, 3, 4, 0, 2, 1, 4, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_15_14_248_18 :
    windowMatches 15 14 248 18 (fun j => ([2, 3, 4, 0, 3, 4, 3, 2, 0, 1, 2, 3, 4, 0, 2, 1, 4, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_15_16_31_16 :
    windowMatches 15 16 31 16 (fun j => ([1, 3, 2, 0, 4, 1, 2, 1, 3, 4, 2, 4, 0, 4, 2, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_15_16_44_20 :
    windowMatches 15 16 44 20 (fun j => ([4, 2, 1, 2, 4, 2, 3, 1, 0, 4, 2, 4, 1, 3, 2, 4, 2, 1, 0, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_15_16_45_18 :
    windowMatches 15 16 45 18 (fun j => ([2, 1, 2, 4, 2, 3, 1, 0, 4, 2, 4, 1, 3, 2, 4, 2, 1, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_16_0_25_16 :
    windowMatches 16 0 25 16 (fun j => ([0, 4, 1, 0, 3, 1, 2, 0, 4, 0, 3, 0, 4, 0, 2, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_16_0_45_24 :
    windowMatches 16 0 45 24 (fun j => ([1, 3, 1, 2, 1, 0, 2, 3, 2, 0, 1, 0, 2, 4, 3, 2, 0, 1, 0, 3, 1, 0, 2, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_16_0_46_24 :
    windowMatches 16 0 46 24 (fun j => ([3, 1, 2, 1, 0, 2, 3, 2, 0, 1, 0, 2, 4, 3, 2, 0, 1, 0, 3, 1, 0, 2, 4, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_16_0_47_24 :
    windowMatches 16 0 47 24 (fun j => ([1, 2, 1, 0, 2, 3, 2, 0, 1, 0, 2, 4, 3, 2, 0, 1, 0, 3, 1, 0, 2, 4, 1, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_16_0_50_22 :
    windowMatches 16 0 50 22 (fun j => ([0, 2, 3, 2, 0, 1, 0, 2, 4, 3, 2, 0, 1, 0, 3, 1, 0, 2, 4, 1, 3, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_16_0_51_22 :
    windowMatches 16 0 51 22 (fun j => ([2, 3, 2, 0, 1, 0, 2, 4, 3, 2, 0, 1, 0, 3, 1, 0, 2, 4, 1, 3, 2, 0] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_16_0_68_20 :
    windowMatches 16 0 68 20 (fun j => ([4, 1, 3, 2, 0, 1, 4, 0, 1, 3, 0, 2, 3, 0, 1, 4, 2, 3, 4, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_16_0_75_16 :
    windowMatches 16 0 75 16 (fun j => ([0, 1, 3, 0, 2, 3, 0, 1, 4, 2, 3, 4, 2, 0, 3, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_16_0_77_16 :
    windowMatches 16 0 77 16 (fun j => ([3, 0, 2, 3, 0, 1, 4, 2, 3, 4, 2, 0, 3, 2, 0, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_16_0_132_18 :
    windowMatches 16 0 132 18 (fun j => ([0, 1, 0, 2, 3, 1, 0, 1, 3, 1, 4, 2, 1, 2, 0, 2, 1, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_16_0_183_18 :
    windowMatches 16 0 183 18 (fun j => ([2, 0, 2, 3, 1, 0, 4, 3, 2, 0, 4, 2, 4, 1, 2, 0, 4, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_16_0_197_16 :
    windowMatches 16 0 197 16 (fun j => ([2, 0, 4, 2, 4, 3, 4, 2, 4, 1, 0, 2, 1, 4, 3, 4] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_16_0_249_18 :
    windowMatches 16 0 249 18 (fun j => ([2, 0, 1, 3, 4, 3, 2, 0, 1, 2, 3, 4, 0, 2, 1, 3, 0, 1] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_16_0_250_18 :
    windowMatches 16 0 250 18 (fun j => ([0, 1, 3, 4, 3, 2, 0, 1, 2, 3, 4, 0, 2, 1, 3, 0, 1, 2] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_16_6_255_16 :
    windowMatches 16 6 255 16 (fun j => ([2, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

theorem match_16_11_249_18 :
    windowMatches 16 11 249 18 (fun j => ([2, 0, 1, 3, 4, 3, 2, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 3] : List Nat)[j]?.getD 0) = true := by
  decide +kernel

#print axioms match_0_1_133_20
end Tangrams.Exceptional
