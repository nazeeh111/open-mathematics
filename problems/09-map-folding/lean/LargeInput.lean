import WordWrite
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

/-! Interval derivation for the physical input 0101101001010111100001011010101001010111101010000010000010000010101000001010100000001010000000101010000000101010100101111010000101111010000101011010100101011010100000101010000101111010100101011010100101011010000000001010100000001010100000101010000000001010100010000010100100111110010000111110001101101100011000111001110001110001111000111000110001110000110000111001110001110001111000111000110001111000101100.
The selected anchor is 0 and the trial word is CCNRNCNNNCNRNRNNNCNNNCNNNSSNSSNSSNNNSSNNNSSSNNSSSNNNSSSNNNCNNCNNRNNCNNRNNRNNCNNRNNNSSNNNRNNCNNCNNRNNCNNRNNSSSSNNNSSSNNNSSNNNSSSSNNNSNSSNNRNNSSNSNNNSSSSNNNSSNNNSSSNNNSSSSNNCNNRNNCNNRNNRNNCNNNSSNNNCNNRNNCNNCNNRNNCNNRNNRNNNSSSNNNSSSNNSSSNNNSSNNNSSNSSNSSNNNRNNNRNNNCNCNRNNNRNCN. -/
namespace Morgan.Packed.LargeInput
open Comb ThreeRows.Bounded.Bits ThreeRows.Rectangles

def input : Word := #[false, true, false, true, true, false, true, false, false, true, false, true, false, true, true, true, true, false, false, false, false, true, false, true, true, false, true, false, true, false, true, false, false, true, false, true, false, true, true, true, true, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, true, false, true, true, true, true, false, true, false, false, false, false, true, false, true, true, true, true, false, true, false, false, false, false, true, false, true, false, true, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, true, false, false, false, false, false, true, false, true, false, false, true, false, false, true, true, true, true, true, false, false, true, false, false, false, false, true, true, true, true, true, false, false, false, true, true, false, true, true, false, true, true, false, false, false, true, true, false, false, false, true, true, true, false, false, true, true, true, false, false, false, true, true, true, false, false, false, true, true, true, true, false, false, false, true, true, true, false, false, false, true, true, false, false, false, true, true, true, false, false, false, false, true, true, false, false, false, false, true, true, true, false, false, true, true, true, false, false, false, true, true, true, false, false, false, true, true, true, true, false, false, false, true, true, true, false, false, false, true, true, false, false, false, true, true, true, true, false, false, false, true, false, true, true, false, false]
abbrev o := layout (strip input) 0

def locallyValid : Nat → Bool
  | 0 => true
  | i+1 => locallyValid i && (vertex input i == 1)

theorem at_vertex {m i : Nat} (h : locallyValid m = true) (e : i<m) :
    vertex input i = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp [locallyValid] at h
    by_cases b : i=m
    · exact b.symm ▸ h.2
    exact ih h.1 (by omega)

theorem valid : locallyValid 135 = true := by decide +kernel

theorem h0 : Free o 0 1 0 :=
      write_leaf (o := o) (i := 0) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h1 : Free o 1 2 0 :=
      write_leaf (o := o) (i := 1) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h2 : Free o 5 6 0 :=
      write_leaf (o := o) (i := 5) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h3 : Free o 4 7 0 :=
      write_pass (o := o) (i := 4) (j := 6)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h2

theorem h4 : Free o 9 10 0 :=
      write_leaf (o := o) (i := 9) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h5 : Free o 8 11 0 :=
      write_pass (o := o) (i := 8) (j := 10)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h4

theorem h6 : Free o 17 18 0 :=
      write_leaf (o := o) (i := 17) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h7 : Free o 16 19 0 :=
      write_pass (o := o) (i := 16) (j := 18)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h6

theorem h8 : Free o 15 20 0 :=
      write_pass (o := o) (i := 15) (j := 19)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h7

theorem h9 : Free o 14 21 0 :=
      write_pass (o := o) (i := 14) (j := 20)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h8

theorem h10 : Free o 21 22 0 :=
      write_leaf (o := o) (i := 21) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h11 : Free o 13 22 0 :=
      write_upper_pos (o := o) (i := 13) (j := 22) (z := 21) (t := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) h9 h10

theorem h12 : Free o 12 23 0 :=
      write_pass (o := o) (i := 12) (j := 22)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h11

theorem h13 : Free o 8 23 0 :=
      write_middle_pos (o := o) (i := 8) (j := 23) (z := 11) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) h5 h12

theorem h14 : Free o 7 24 0 :=
      write_pass (o := o) (i := 7) (j := 23)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h13

theorem h15 : Free o 3 24 0 :=
      write_upper_pos (o := o) (i := 3) (j := 24) (z := 7) (t := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) h3 h14

theorem h16 : Free o 2 25 0 :=
      write_pass (o := o) (i := 2) (j := 24)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h15

theorem h17 : Free o 2 26 (-1) :=
      write_skip_pos (o := o) (i := 2) (j := 25) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h16

theorem h18 : Free o 58 59 0 :=
      write_leaf (o := o) (i := 58) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h19 : Free o 61 62 0 :=
      write_leaf (o := o) (i := 61) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h20 : Free o 60 63 0 :=
      write_pass (o := o) (i := 60) (j := 62)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h19

theorem h21 : Free o 59 64 0 :=
      write_pass (o := o) (i := 59) (j := 63)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h20

theorem h22 : Free o 67 68 0 :=
      write_leaf (o := o) (i := 67) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h23 : Free o 66 69 0 :=
      write_pass (o := o) (i := 66) (j := 68)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h22

theorem h24 : Free o 65 70 0 :=
      write_pass (o := o) (i := 65) (j := 69)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h23

theorem h25 : Free o 59 70 0 :=
      write_middle_pos (o := o) (i := 59) (j := 70) (z := 64) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) h21 h24

theorem h26 : Free o 58 71 0 :=
      write_upper_neg (o := o) (i := 58) (j := 70) (z := 59) (t := 0) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h18 h25

theorem h27 : Free o 57 72 0 :=
      write_pass (o := o) (i := 57) (j := 71)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h26

theorem h28 : Free o 56 73 0 :=
      write_pass (o := o) (i := 56) (j := 72)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h27

theorem h29 : Free o 76 77 0 :=
      write_leaf (o := o) (i := 76) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h30 : Free o 75 78 0 :=
      write_pass (o := o) (i := 75) (j := 77)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h29

theorem h31 : Free o 74 79 0 :=
      write_pass (o := o) (i := 74) (j := 78)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h30

theorem h32 : Free o 91 92 0 :=
      write_leaf (o := o) (i := 91) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h33 : Free o 94 95 0 :=
      write_leaf (o := o) (i := 94) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h34 : Free o 93 96 0 :=
      write_pass (o := o) (i := 93) (j := 95)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h33

theorem h35 : Free o 92 97 0 :=
      write_pass (o := o) (i := 92) (j := 96)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h34

theorem h36 : Free o 91 98 0 :=
      write_lower_pos (o := o) (i := 91) (j := 97) (z := 92) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h32 h35

theorem h37 : Free o 90 99 0 :=
      write_pass (o := o) (i := 90) (j := 98)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h36

theorem h38 : Free o 89 100 0 :=
      write_pass (o := o) (i := 89) (j := 99)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h37

theorem h39 : Free o 100 101 0 :=
      write_leaf (o := o) (i := 100) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h40 : Free o 88 101 0 :=
      write_lower_neg (o := o) (i := 88) (j := 101) (z := 100) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h38 h39

theorem h41 : Free o 87 102 0 :=
      write_pass (o := o) (i := 87) (j := 101)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h40

theorem h42 : Free o 86 103 0 :=
      write_pass (o := o) (i := 86) (j := 102)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h41

theorem h43 : Free o 85 103 1 :=
      write_skip_neg (o := o) (i := 85) (j := 103) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h42

theorem h44 : Free o 84 103 0 :=
      write_skip_neg (o := o) (i := 84) (j := 103) (s := 1)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h43

theorem h45 : Free o 83 103 (-1) :=
      write_skip_neg (o := o) (i := 83) (j := 103) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h44

theorem h46 : Free o 82 103 0 :=
      write_skip_neg (o := o) (i := 82) (j := 103) (s := (-1))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h45

theorem h47 : Free o 81 103 1 :=
      write_skip_neg (o := o) (i := 81) (j := 103) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h46

theorem h48 : Free o 80 103 2 :=
      write_skip_neg (o := o) (i := 80) (j := 103) (s := 1)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h47

theorem h49 : Free o 74 103 2 :=
      write_middle_neg (o := o) (i := 74) (j := 103) (z := 79) (t := 2) (s := 2)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h31 h48

theorem h50 : Free o 56 103 2 :=
      write_middle_neg (o := o) (i := 56) (j := 103) (z := 73) (t := 2) (s := 2)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h28 h49

theorem h51 : Free o 55 103 3 :=
      write_skip_neg (o := o) (i := 55) (j := 103) (s := 2)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h50

theorem h52 : Free o 54 103 2 :=
      write_skip_neg (o := o) (i := 54) (j := 103) (s := 3)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h51

theorem h53 : Free o 53 103 1 :=
      write_skip_neg (o := o) (i := 53) (j := 103) (s := 2)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h52

theorem h54 : Free o 52 103 0 :=
      write_skip_neg (o := o) (i := 52) (j := 103) (s := 1)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h53

theorem h55 : Free o 51 103 1 :=
      write_skip_neg (o := o) (i := 51) (j := 103) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h54

theorem h56 : Free o 50 103 2 :=
      write_skip_neg (o := o) (i := 50) (j := 103) (s := 1)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h55

theorem h57 : Free o 49 103 3 :=
      write_skip_neg (o := o) (i := 49) (j := 103) (s := 2)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h56

theorem h58 : Free o 48 103 2 :=
      write_skip_neg (o := o) (i := 48) (j := 103) (s := 3)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h57

theorem h59 : Free o 47 103 1 :=
      write_skip_neg (o := o) (i := 47) (j := 103) (s := 2)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h58

theorem h60 : Free o 46 103 0 :=
      write_skip_neg (o := o) (i := 46) (j := 103) (s := 1)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h59

theorem h61 : Free o 45 103 1 :=
      write_skip_neg (o := o) (i := 45) (j := 103) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h60

theorem h62 : Free o 44 103 2 :=
      write_skip_neg (o := o) (i := 44) (j := 103) (s := 1)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h61

theorem h63 : Free o 43 103 1 :=
      write_skip_neg (o := o) (i := 43) (j := 103) (s := 2)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h62

theorem h64 : Free o 42 103 0 :=
      write_skip_neg (o := o) (i := 42) (j := 103) (s := 1)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h63

theorem h65 : Free o 41 103 (-1) :=
      write_skip_neg (o := o) (i := 41) (j := 103) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h64

theorem h66 : Free o 40 103 0 :=
      write_skip_neg (o := o) (i := 40) (j := 103) (s := (-1))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h65

theorem h67 : Free o 39 103 1 :=
      write_skip_neg (o := o) (i := 39) (j := 103) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h66

theorem h68 : Free o 38 103 2 :=
      write_skip_neg (o := o) (i := 38) (j := 103) (s := 1)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h67

theorem h69 : Free o 37 103 1 :=
      write_skip_neg (o := o) (i := 37) (j := 103) (s := 2)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h68

theorem h70 : Free o 36 103 0 :=
      write_skip_neg (o := o) (i := 36) (j := 103) (s := 1)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h69

theorem h71 : Free o 35 103 1 :=
      write_skip_neg (o := o) (i := 35) (j := 103) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h70

theorem h72 : Free o 34 103 2 :=
      write_skip_neg (o := o) (i := 34) (j := 103) (s := 1)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h71

theorem h73 : Free o 33 103 3 :=
      write_skip_neg (o := o) (i := 33) (j := 103) (s := 2)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h72

theorem h74 : Free o 32 103 2 :=
      write_skip_neg (o := o) (i := 32) (j := 103) (s := 3)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h73

theorem h75 : Free o 31 103 1 :=
      write_skip_neg (o := o) (i := 31) (j := 103) (s := 2)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h74

theorem h76 : Free o 30 103 2 :=
      write_skip_neg (o := o) (i := 30) (j := 103) (s := 1)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h75

theorem h77 : Free o 29 103 1 :=
      write_skip_neg (o := o) (i := 29) (j := 103) (s := 2)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h76

theorem h78 : Free o 28 103 0 :=
      write_skip_neg (o := o) (i := 28) (j := 103) (s := 1)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h77

theorem h79 : Free o 27 103 1 :=
      write_skip_neg (o := o) (i := 27) (j := 103) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h78

theorem h80 : Free o 26 103 0 :=
      write_skip_neg (o := o) (i := 26) (j := 103) (s := 1)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h79

theorem h81 : Free o 2 104 (-1) :=
      write_lower_pos (o := o) (i := 2) (j := 103) (z := 26) (s := (-1))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h17 h80

theorem h82 : Free o 2 105 0 :=
      write_skip_pos (o := o) (i := 2) (j := 104) (s := (-1))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h81

theorem h83 : Free o 2 106 1 :=
      write_skip_pos (o := o) (i := 2) (j := 105) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h82

theorem h84 : Free o 2 107 0 :=
      write_skip_pos (o := o) (i := 2) (j := 106) (s := 1)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h83

theorem h85 : Free o 2 108 (-1) :=
      write_skip_pos (o := o) (i := 2) (j := 107) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h84

theorem h86 : Free o 2 109 (-2) :=
      write_skip_pos (o := o) (i := 2) (j := 108) (s := (-1))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h85

theorem h87 : Free o 2 110 (-3) :=
      write_skip_pos (o := o) (i := 2) (j := 109) (s := (-2))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h86

theorem h88 : Free o 2 111 (-2) :=
      write_skip_pos (o := o) (i := 2) (j := 110) (s := (-3))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h87

theorem h89 : Free o 2 112 (-1) :=
      write_skip_pos (o := o) (i := 2) (j := 111) (s := (-2))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h88

theorem h90 : Free o 2 113 0 :=
      write_skip_pos (o := o) (i := 2) (j := 112) (s := (-1))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h89

theorem h91 : Free o 2 114 (-1) :=
      write_skip_pos (o := o) (i := 2) (j := 113) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h90

theorem h92 : Free o 2 115 (-2) :=
      write_skip_pos (o := o) (i := 2) (j := 114) (s := (-1))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h91

theorem h93 : Free o 2 116 (-3) :=
      write_skip_pos (o := o) (i := 2) (j := 115) (s := (-2))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h92

theorem h94 : Free o 2 117 (-2) :=
      write_skip_pos (o := o) (i := 2) (j := 116) (s := (-3))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h93

theorem h95 : Free o 2 118 (-1) :=
      write_skip_pos (o := o) (i := 2) (j := 117) (s := (-2))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h94

theorem h96 : Free o 2 119 0 :=
      write_skip_pos (o := o) (i := 2) (j := 118) (s := (-1))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h95

theorem h97 : Free o 2 120 (-1) :=
      write_skip_pos (o := o) (i := 2) (j := 119) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h96

theorem h98 : Free o 2 121 (-2) :=
      write_skip_pos (o := o) (i := 2) (j := 120) (s := (-1))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h97

theorem h99 : Free o 2 122 (-1) :=
      write_skip_pos (o := o) (i := 2) (j := 121) (s := (-2))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h98

theorem h100 : Free o 2 123 0 :=
      write_skip_pos (o := o) (i := 2) (j := 122) (s := (-1))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h99

theorem h101 : Free o 2 124 1 :=
      write_skip_pos (o := o) (i := 2) (j := 123) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h100

theorem h102 : Free o 2 125 0 :=
      write_skip_pos (o := o) (i := 2) (j := 124) (s := 1)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h101

theorem h103 : Free o 2 126 (-1) :=
      write_skip_pos (o := o) (i := 2) (j := 125) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h102

theorem h104 : Free o 2 127 (-2) :=
      write_skip_pos (o := o) (i := 2) (j := 126) (s := (-1))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h103

theorem h105 : Free o 2 128 (-3) :=
      write_skip_pos (o := o) (i := 2) (j := 127) (s := (-2))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h104

theorem h106 : Free o 2 129 (-2) :=
      write_skip_pos (o := o) (i := 2) (j := 128) (s := (-3))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h105

theorem h107 : Free o 2 130 (-1) :=
      write_skip_pos (o := o) (i := 2) (j := 129) (s := (-2))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h106

theorem h108 : Free o 2 131 0 :=
      write_skip_pos (o := o) (i := 2) (j := 130) (s := (-1))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h107

theorem h109 : Free o 2 132 (-1) :=
      write_skip_pos (o := o) (i := 2) (j := 131) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h108

theorem h110 : Free o 2 133 0 :=
      write_skip_pos (o := o) (i := 2) (j := 132) (s := (-1))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h109

theorem h111 : Free o 2 134 (-1) :=
      write_skip_pos (o := o) (i := 2) (j := 133) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h110

theorem h112 : Free o 2 135 (-2) :=
      write_skip_pos (o := o) (i := 2) (j := 134) (s := (-1))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h111

theorem h113 : Free o 2 136 (-1) :=
      write_skip_pos (o := o) (i := 2) (j := 135) (s := (-2))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h112

theorem h114 : Free o 2 137 0 :=
      write_skip_pos (o := o) (i := 2) (j := 136) (s := (-1))
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h113

theorem h115 : Free o 1 138 0 :=
      write_upper_neg (o := o) (i := 1) (j := 137) (z := 2) (t := 0) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h1 h114

theorem h116 : Free o 1 139 0 :=
      write_free (o := o) (j := 138) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h115

theorem h117 : Free o 1 140 0 :=
      write_free (o := o) (j := 139) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h116

theorem h118 : Free o 1 141 0 :=
      write_free (o := o) (j := 140) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h117

theorem h119 : Free o 1 142 0 :=
      write_free (o := o) (j := 141) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h118

theorem h120 : Free o 1 143 0 :=
      write_free (o := o) (j := 142) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h119

theorem h121 : Free o 1 144 0 :=
      write_free (o := o) (j := 143) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h120

theorem h122 : Free o 1 145 0 :=
      write_free (o := o) (j := 144) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h121

theorem h123 : Free o 1 146 0 :=
      write_free (o := o) (j := 145) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h122

theorem h124 : Free o 1 147 0 :=
      write_free (o := o) (j := 146) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h123

theorem h125 : Free o 1 148 0 :=
      write_free (o := o) (j := 147) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h124

theorem h126 : Free o 1 149 0 :=
      write_free (o := o) (j := 148) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h125

theorem h127 : Free o 1 150 0 :=
      write_free (o := o) (j := 149) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h126

theorem h128 : Free o 1 151 0 :=
      write_free (o := o) (j := 150) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h127

theorem h129 : Free o 1 152 0 :=
      write_free (o := o) (j := 151) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h128

theorem h130 : Free o 1 153 0 :=
      write_free (o := o) (j := 152) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h129

theorem h131 : Free o 1 154 0 :=
      write_free (o := o) (j := 153) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h130

theorem h132 : Free o 1 155 0 :=
      write_free (o := o) (j := 154) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h131

theorem h133 : Free o 1 156 0 :=
      write_free (o := o) (j := 155) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h132

theorem h134 : Free o 1 157 0 :=
      write_free (o := o) (j := 156) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h133

theorem h135 : Free o 1 158 0 :=
      write_free (o := o) (j := 157) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h134

theorem h136 : Free o 1 159 0 :=
      write_free (o := o) (j := 158) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h135

theorem h137 : Free o 1 160 0 :=
      write_free (o := o) (j := 159) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h136

theorem h138 : Free o 1 161 0 :=
      write_free (o := o) (j := 160) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h137

theorem h139 : Free o 1 162 0 :=
      write_free (o := o) (j := 161) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h138

theorem h140 : Free o 1 163 0 :=
      write_free (o := o) (j := 162) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h139

theorem h141 : Free o 1 164 0 :=
      write_free (o := o) (j := 163) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h140

theorem h142 : Free o 1 165 0 :=
      write_free (o := o) (j := 164) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h141

theorem h143 : Free o 1 166 0 :=
      write_free (o := o) (j := 165) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h142

theorem h144 : Free o 1 167 0 :=
      write_free (o := o) (j := 166) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h143

theorem h145 : Free o 1 168 0 :=
      write_free (o := o) (j := 167) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h144

theorem h146 : Free o 1 169 0 :=
      write_free (o := o) (j := 168) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h145

theorem h147 : Free o 171 172 0 :=
      write_leaf (o := o) (i := 171) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h148 : Free o 170 173 0 :=
      write_pass (o := o) (i := 170) (j := 172)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h147

theorem h149 : Free o 169 174 0 :=
      write_pass (o := o) (i := 169) (j := 173)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h148

theorem h150 : Free o 177 178 0 :=
      write_leaf (o := o) (i := 177) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h151 : Free o 176 179 0 :=
      write_pass (o := o) (i := 176) (j := 178)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h150

theorem h152 : Free o 175 180 0 :=
      write_pass (o := o) (i := 175) (j := 179)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h151

theorem h153 : Free o 169 180 0 :=
      write_middle_pos (o := o) (i := 169) (j := 180) (z := 174) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) h149 h152

theorem h154 : Free o 1 181 0 :=
      write_upper_neg (o := o) (i := 1) (j := 180) (z := 169) (t := 0) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h146 h153

theorem h155 : Free o 1 182 0 :=
      write_free (o := o) (j := 181) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h154

theorem h156 : Free o 1 183 0 :=
      write_free (o := o) (j := 182) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h155

theorem h157 : Free o 186 187 0 :=
      write_leaf (o := o) (i := 186) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h158 : Free o 185 187 1 :=
      write_skip_neg (o := o) (i := 185) (j := 187) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h157

theorem h159 : Free o 184 187 2 :=
      write_skip_neg (o := o) (i := 184) (j := 187) (s := 1)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h158

theorem h160 : Free o 1 187 0 :=
      write_middle_neg (o := o) (i := 1) (j := 187) (z := 183) (t := 2) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h156 h159

theorem h161 : Free o 1 188 0 :=
      write_free (o := o) (j := 187) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h160

theorem h162 : Free o 1 189 0 :=
      write_free (o := o) (j := 188) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h161

theorem h163 : Free o 1 190 0 :=
      write_free (o := o) (j := 189) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h162

theorem h164 : Free o 1 191 0 :=
      write_free (o := o) (j := 190) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h163

theorem h165 : Free o 1 192 0 :=
      write_free (o := o) (j := 191) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h164

theorem h166 : Free o 1 193 0 :=
      write_free (o := o) (j := 192) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h165

theorem h167 : Free o 195 196 0 :=
      write_leaf (o := o) (i := 195) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h168 : Free o 201 202 0 :=
      write_leaf (o := o) (i := 201) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h169 : Free o 204 205 0 :=
      write_leaf (o := o) (i := 204) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h170 : Free o 203 206 0 :=
      write_pass (o := o) (i := 203) (j := 205)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h169

theorem h171 : Free o 202 207 0 :=
      write_pass (o := o) (i := 202) (j := 206)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h170

theorem h172 : Free o 201 208 0 :=
      write_lower_pos (o := o) (i := 201) (j := 207) (z := 202) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h168 h171

theorem h173 : Free o 200 209 0 :=
      write_pass (o := o) (i := 200) (j := 208)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h172

theorem h174 : Free o 199 210 0 :=
      write_pass (o := o) (i := 199) (j := 209)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h173

theorem h175 : Free o 210 211 0 :=
      write_leaf (o := o) (i := 210) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h176 : Free o 198 211 0 :=
      write_lower_neg (o := o) (i := 198) (j := 211) (z := 210) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h174 h175

theorem h177 : Free o 197 212 0 :=
      write_pass (o := o) (i := 197) (j := 211)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h176

theorem h178 : Free o 196 213 0 :=
      write_pass (o := o) (i := 196) (j := 212)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h177

theorem h179 : Free o 195 214 0 :=
      write_lower_pos (o := o) (i := 195) (j := 213) (z := 196) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h167 h178

theorem h180 : Free o 194 215 0 :=
      write_pass (o := o) (i := 194) (j := 214)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h179

theorem h181 : Free o 193 216 0 :=
      write_pass (o := o) (i := 193) (j := 215)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h180

theorem h182 : Free o 1 217 0 :=
      write_upper_neg (o := o) (i := 1) (j := 216) (z := 193) (t := 0) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) h166 h181

theorem h183 : Free o 1 218 0 :=
      write_free (o := o) (j := 217) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h182

theorem h184 : Free o 1 219 0 :=
      write_free (o := o) (j := 218) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h183

theorem h185 : Free o 1 220 0 :=
      write_free (o := o) (j := 219) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h184

theorem h186 : Free o 1 221 0 :=
      write_free (o := o) (j := 220) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h185

theorem h187 : Free o 1 222 0 :=
      write_free (o := o) (j := 221) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h186

theorem h188 : Free o 1 223 0 :=
      write_free (o := o) (j := 222) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h187

theorem h189 : Free o 1 224 0 :=
      write_free (o := o) (j := 223) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h188

theorem h190 : Free o 1 225 0 :=
      write_free (o := o) (j := 224) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h189

theorem h191 : Free o 1 226 0 :=
      write_free (o := o) (j := 225) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h190

theorem h192 : Free o 1 227 0 :=
      write_free (o := o) (j := 226) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h191

theorem h193 : Free o 1 228 0 :=
      write_free (o := o) (j := 227) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h192

theorem h194 : Free o 1 229 0 :=
      write_free (o := o) (j := 228) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h193

theorem h195 : Free o 1 230 0 :=
      write_free (o := o) (j := 229) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h194

theorem h196 : Free o 1 231 0 :=
      write_free (o := o) (j := 230) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h195

theorem h197 : Free o 1 232 0 :=
      write_free (o := o) (j := 231) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h196

theorem h198 : Free o 1 233 0 :=
      write_free (o := o) (j := 232) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h197

theorem h199 : Free o 1 234 0 :=
      write_free (o := o) (j := 233) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h198

theorem h200 : Free o 1 235 0 :=
      write_free (o := o) (j := 234) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h199

theorem h201 : Free o 1 236 0 :=
      write_free (o := o) (j := 235) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h200

theorem h202 : Free o 1 237 0 :=
      write_free (o := o) (j := 236) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h201

theorem h203 : Free o 1 238 0 :=
      write_free (o := o) (j := 237) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h202

theorem h204 : Free o 1 239 0 :=
      write_free (o := o) (j := 238) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h203

theorem h205 : Free o 1 240 0 :=
      write_free (o := o) (j := 239) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h204

theorem h206 : Free o 1 241 0 :=
      write_free (o := o) (j := 240) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h205

theorem h207 : Free o 1 242 0 :=
      write_free (o := o) (j := 241) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h206

theorem h208 : Free o 1 243 0 :=
      write_free (o := o) (j := 242) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h207

theorem h209 : Free o 1 244 0 :=
      write_free (o := o) (j := 243) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h208

theorem h210 : Free o 1 245 0 :=
      write_free (o := o) (j := 244) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h209

theorem h211 : Free o 1 246 0 :=
      write_free (o := o) (j := 245) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h210

theorem h212 : Free o 1 247 0 :=
      write_free (o := o) (j := 246) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h211

theorem h213 : Free o 1 248 0 :=
      write_free (o := o) (j := 247) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h212

theorem h214 : Free o 1 249 0 :=
      write_free (o := o) (j := 248) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h213

theorem h215 : Free o 1 250 0 :=
      write_free (o := o) (j := 249) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h214

theorem h216 : Free o 1 251 0 :=
      write_free (o := o) (j := 250) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h215

theorem h217 : Free o 1 252 0 :=
      write_free (o := o) (j := 251) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h216

theorem h218 : Free o 1 253 0 :=
      write_free (o := o) (j := 252) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h217

theorem h219 : Free o 0 254 0 :=
      write_lower_pos (o := o) (i := 0) (j := 253) (z := 1) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h0 h218

theorem h220 : Free o 0 255 0 :=
      write_skip_left (o := o) (j := 254)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h219

theorem h221 : Free o 0 256 0 :=
      write_skip_left (o := o) (j := 255)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h220

theorem h222 : Free o 0 257 0 :=
      write_skip_left (o := o) (j := 256)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h221

theorem h223 : Free o 261 262 0 :=
      write_leaf (o := o) (i := 261) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h224 : Free o 263 264 0 :=
      write_leaf (o := o) (i := 263) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h225 : Free o 262 265 0 :=
      write_pass (o := o) (i := 262) (j := 264)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h224

theorem h226 : Free o 261 266 0 :=
      write_lower_pos (o := o) (i := 261) (j := 265) (z := 262) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ h223 h225

theorem h227 : Free o 260 267 0 :=
      write_pass (o := o) (i := 260) (j := 266)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h226

theorem h228 : Free o 259 268 0 :=
      write_pass (o := o) (i := 259) (j := 267)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h227

theorem h229 : Free o 258 269 0 :=
      write_pass (o := o) (i := 258) (j := 268)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h228

theorem h230 : Free o 271 272 0 :=
      write_leaf (o := o) (i := 271) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩

theorem h231 : Free o 270 273 0 :=
      write_pass (o := o) (i := 270) (j := 272)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) h230

theorem h232 : Free o 258 273 0 :=
      write_middle_pos (o := o) (i := 258) (j := 273) (z := 269) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) h229 h231

theorem h233 : Free o 0 273 0 :=
      write_middle_pos (o := o) (i := 0) (j := 273) (z := 257) (s := 0)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) h222 h232

theorem accepted : Boundary.marked input := by
  refine of_full_interval (k := 0) (by decide) ?_ ?_ ?_
  · intro i hi
    change i+1 < 136 at hi
    exact at_vertex valid (by omega)
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact h233

theorem folds : atHeight 2 input := sound input accepted

#print axioms accepted
#print axioms folds
end Morgan.Packed.LargeInput
