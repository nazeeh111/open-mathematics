import SplitCertificate
open AJTSplit
set_option maxRecDepth 100000
set_option maxHeartbeats 90000000
namespace AJTFourteenTable
def line0 : List Int := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
theorem checked0 : (List.range 15).map (krav 14 0) = line0 := by rfl
def line1 : List Int := [56, 51, 46, 41, 36, 31, 26, 21, 16, 11, 6, 1, -4, -9, -14]
theorem checked1 : (List.range 15).map (krav 14 1) = line1 := by rfl
def line2 : List Int := [1456, 1196, 961, 751, 566, 406, 271, 161, 76, 16, -19, -29, -14, 26, 91]
theorem checked2 : (List.range 15).map (krav 14 2) = line2 := by rfl
def line3 : List Int := [23296, 17056, 12016, 8051, 5036, 2846, 1356, 441, -24, -164, -104, 31, 116, 26, -364]
theorem checked3 : (List.range 15).map (krav 14 3) = line3 := by rfl
def line4 : List Int := [256256, 164736, 99616, 55396, 27201, 10781, 2511, -609, -954, -274, 306, 286, -209, -429, 1001]
theorem checked4 : (List.range 15).map (krav 14 4) = line4 := by rfl
def line5 : List Int := [2050048, 1134848, 571648, 250448, 86248, 15923, -4902, -4977, -552, 1498, 548, -902, -352, 1573, -2002]
theorem checked5 : (List.range 15).map (krav 14 5) = line5 := by rfl
def line6 : List Int := [12300288, 5710848, 2289408, 715968, 120528, -29412, -25727, -917, 6268, 828, -2862, 198, 2508, -3432, 3003]
theorem checked6 : (List.range 15).map (krav 14 6) = line6 := by rfl
def line7 : List Int := [56229888, 21086208, 6217728, 1064448, -133632, -136512, -4192, 25203, 1048, -8532, 2088, 4158, -6072, 5148, -3432]
theorem checked7 : (List.range 15).map (krav 14 7) = line7 := by rfl
def line8 : List Int := [196804608, 56229888, 10272768, -202752, -732672, -52992, 100288, 3668, -25727, 7353, 7533, -11187, 8943, -5577, 3003]
theorem checked8 : (List.range 15).map (krav 14 8) = line8 := by rfl
def line9 : List Int := [524812288, 103088128, 5767168, -3694592, -561152, 383488, 35328, -79632, 19608, 15923, -21562, 15653, -8932, 4433, -2002]
theorem checked9 : (List.range 15).map (krav 14 9) = line9 := by rfl
def line10 : List Int := [1049624576, 112459776, -13697024, -4685824, 1253376, 280576, -244224, 38976, 40176, -43124, 27201, -13849, 6226, -2574, 1001]
theorem checked10 : (List.range 15).map (krav 14 10) = line10 := by rfl
def line11 : List Int := [1526726656, 27262976, -30408704, 2031616, 1703936, -671744, 24576, 112896, -86784, 45536, -20144, 8051, -3004, 1066, -364]
theorem checked11 : (List.range 15).map (krav 14 11) = line11 := by rfl
def line12 : List Int := [1526726656, -109051904, -14680064, 7602176, -1245184, -262144, 311296, -164864, 69376, -25984, 9056, -3004, 961, -299, 91]
theorem checked12 : (List.range 15).map (krav 14 12) = line12 := by rfl
def line13 : List Int := [939524096, -150994944, 16777216, 1048576, -1572864, 720896, -262144, 86016, -26624, 7936, -2304, 656, -184, 51, -14]
theorem checked13 : (List.range 15).map (krav 14 13) = line13 := by rfl
def line14 : List Int := [268435456, -67108864, 16777216, -4194304, 1048576, -262144, 65536, -16384, 4096, -1024, 256, -64, 16, -4, 1]
theorem checked14 : (List.range 15).map (krav 14 14) = line14 := by rfl
def values : List (List Int) := [line0, line1, line2, line3, line4, line5, line6, line7, line8, line9, line10, line11, line12, line13, line14]
private theorem consEqual {a b : List Int} {c d : List (List Int)} (h : a=b) (j : c=d) : a::c = b::d := by rw [h,j]
theorem tableCorrect : ((List.range 15).map fun i => (List.range 15).map (krav 14 i)) = values := by
  exact (consEqual checked0
      (consEqual checked1
      (consEqual checked2
      (consEqual checked3
      (consEqual checked4
      (consEqual checked5
      (consEqual checked6
      (consEqual checked7
      (consEqual checked8
      (consEqual checked9
      (consEqual checked10
      (consEqual checked11
      (consEqual checked12
      (consEqual checked13
      (consEqual checked14
      (rfl : ([] : List (List Int)) = []))))))))))))))))
#print axioms tableCorrect
end AJTFourteenTable
