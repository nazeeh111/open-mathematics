import SignParity

namespace SignParity

-- BEGIN GENERATED CERTIFICATES

set_option Elab.async false

private def check130 : Nat × Nat × List Nat → Bool := fun (s,t,ks) =>
  certified 130 (s ^^^ (s &&& t)) (s &&& t) ks

private def batch130_0 : List (Nat × Nat × List Nat) := [
  (0x16690a4d4abba71c688ab536bda65ff, 0xc47efae968aba5a2820773fffff, [20, 21, 25, 40, 42, 45, 46, 48, 51, 53, 57, 63, 64, 67, 74, 77, 82, 83, 84, 87, 88, 89, 93, 95, 96, 97, 98]),
  (0xd0079516b4ad67ae28652b4a5d587fd3, 0xae92da2bffffffffffff, [10, 22, 23, 24, 28, 32, 35, 37, 38, 41, 43, 45, 46, 47, 50, 54, 55, 56, 59, 62, 63, 64, 65, 69, 72, 76, 77]),
  (0x14a50ef89660c11d551df3e65b823d6b5, 0x32aacffffffffffffff, [3, 8, 9, 14, 16, 19, 20, 21, 24, 25, 26, 27, 28, 31, 33, 35, 36, 38, 41, 42, 43, 46, 47, 49, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 64, 67, 68, 70]),
  (0x1ddfc02f542ff0111ffffffff, 0x135842646a19a6729ac6699ea766f794d, [18, 25, 29, 30, 32, 33, 36, 37, 38, 40, 41, 43, 45, 46, 49, 50, 51, 55, 56, 58, 59, 61, 63, 66, 68, 69, 71, 72, 73, 74, 75, 76, 78, 80, 82, 83, 85, 86, 88, 89, 91, 95])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_0_ok : batch130_0.all check130 = true := by decide

private def batch130_1 : List (Nat × Nat × List Nat) := [
  (0x39192c803de10ffb2d9d8ffffff, 0x1afc1e1b53c1534eaa34d5f0d49e1f029, [23, 25, 31, 39, 43, 46, 47, 54, 55, 58, 61, 62, 63, 64, 67, 71, 72, 73, 74, 75, 77, 78, 80, 81, 84, 85, 87, 89, 100, 103]),
  (0x7e50e484670dcab13c677b63d607ff, 0x308efffe00023bcfffffffff, [14, 21, 22, 26, 27, 32, 33, 36, 40, 42, 43, 45, 47, 50, 52, 53, 54, 55, 57, 58, 61, 62, 64, 65, 68, 69, 70, 73, 75, 78, 80, 81, 82]),
  (0xb464df1c64aac1a9f2ab671c13674bf, 0x19d9eaff8eac82fb2a3802a1919fff, [13, 34, 37, 38, 40, 41, 42, 47, 52, 57, 61, 62, 64, 66, 68, 71, 73, 75, 80, 84, 86, 88, 90, 92, 93, 95, 96, 99, 101, 103, 104, 107, 108, 109]),
  (0xd231631d0fc06a56a7f03d1ce5ced3f, 0x5997ffffffffffffff, [3, 5, 6, 7, 8, 11, 12, 14, 19, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 39, 40, 42, 45, 46, 47, 50, 52, 53, 55, 57, 59, 60, 61])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_1_ok : batch130_1.all check130 = true := by decide

private def batch130_2 : List (Nat × Nat × List Nat) := [
  (0x135842646a19a6729ac6699ea766f794d, 0x1ddfc02f542ff0111ffffffff, [18, 25, 29, 30, 32, 33, 36, 37, 38, 40, 41, 43, 45, 46, 49, 50, 51, 55, 56, 58, 59, 61, 63, 66, 68, 69, 71, 72, 73, 74, 75, 76, 78, 80, 82, 83, 85, 86, 88, 89, 91, 95]),
  (0x63049e556512dd65561b7ce7ffff, 0x2e0c3eb43c25f5416f0f4a0f3e2fff, [11, 22, 25, 28, 34, 37, 39, 41, 43, 52, 53, 56, 57, 58, 60, 61, 66, 67, 69, 70, 73, 74, 75, 77, 80, 81, 84, 85, 87, 88, 97, 98]),
  (0xc9c7e4903f19b7e0499c0fdb6071b3f, 0x4d68751e1d47a537ffffffff, [22, 25, 26, 28, 31, 34, 37, 40, 42, 43, 44, 45, 47, 48, 49, 51, 53, 54, 58, 61, 63, 74, 75, 76, 79, 82, 83, 84, 85, 86, 87]),
  (0x16fd69261bfb355c67154c809e6da5025, 0x19c00edc8959d195bb123ff19ffff, [10, 25, 26, 28, 32, 44, 48, 54, 63, 70, 73, 74, 77, 78, 80, 81, 86, 87, 88, 90, 92, 93, 94, 97, 98, 100, 101, 102, 104, 106, 109, 111])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_2_ok : batch130_2.all check130 = true := by decide

private def batch130_3 : List (Nat × Nat × List Nat) := [
  (0x1454a8e54dacb7b599484b293563ab575, 0x3e90b1bbc1ba4de13689f089cbda0ff, [102, 107, 115]),
  (0x54d735de92da114c5357ffffff, 0xf454d1b5bf2c7e354e072c0949d35743, [21, 28, 29, 32, 36, 38, 40, 41, 43, 44, 45, 47, 49, 52, 53, 54, 61, 62, 65, 67, 70, 71, 73, 77, 78, 80, 83, 85, 86, 87, 90, 94, 95, 98, 100]),
  (0x3c73934396429d72c51af658f4d8c70f, 0x220e0175c1f145fe3eefffffff, [22, 31, 32, 35, 36, 42, 45, 48, 50, 54, 55, 56, 57, 60, 61, 62, 64, 66, 68, 70, 73, 74, 77, 79, 80, 82, 84, 85, 86, 88, 94, 95]),
  (0x3e90b1bbc1ba4de13689f089cbda0ff, 0x1454a8e54dacb7b599484b293563ab575, [102, 107, 115])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_3_ok : batch130_3.all check130 = true := by decide

private def batch130_4 : List (Nat × Nat × List Nat) := [
  (0x1e7ef7541608f74b1cb443be5f5442061, 0x1f8d6dda8ddbd1d0913a9125381fff, [14, 21, 22, 30, 45, 48, 55, 56, 57, 60, 61, 65, 66, 67, 69, 73, 74, 75, 77, 79, 81, 83, 84, 89, 90, 92, 93, 96, 97, 101, 103, 105, 106, 109, 112, 113, 114, 115]),
  (0x107d84e99b996bd7e050a59899a37907d, 0x1d982f991ffffffffffff, [18, 21, 22, 24, 27, 29, 31, 32, 33, 36, 39, 41, 43, 44, 45, 46, 47, 51, 54, 55, 57, 59, 62, 63, 64, 65, 66, 71, 75, 76, 77]),
  (0xc9bdf891277e1751d45e046ddb8109b3, 0x78a4556001e55dd11561ffe5576b87f, [17, 25, 29, 43, 47, 56, 57, 58, 60, 61, 66, 67, 68, 69, 72, 79, 86, 89, 90, 91, 95, 96, 98, 99, 101, 102, 104, 108, 109, 111, 115, 116, 118]),
  (0x46e2ecb48a91d1dabb4b22e277fff, 0x197a29128c5e40cab3f6173addae859f, [15, 21, 22, 28, 36, 44, 45, 48, 49, 57, 61, 62, 66, 69, 75, 76, 77, 80, 81, 84, 85, 86, 88, 90, 93, 95, 96, 97, 100, 101, 102, 104, 106, 107, 108])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_4_ok : batch130_4.all check130 = true := by decide

private def batch130_5 : List (Nat × Nat × List Nat) := [
  (0x2bc2bc2bc2bc2bc2f0af0af0af0af0af, 0xccccccccccccccc57333333333333333, [1, 18, 43, 44, 45, 65, 69, 77, 81, 83, 102, 105, 113]),
  (0x680b33dd74dde1134510ccbfa7fff, 0xb4cd2ae7a81fa862ad334bfffff, [25, 30, 32, 33, 35, 38, 41, 42, 45, 49, 53, 54, 55, 56, 60, 62, 63, 64, 67, 74, 75, 77, 80, 82, 85, 89, 92]),
  (0x2e0c3eb43c25f5416f0f4a0f3e2fff, 0x63049e556512dd65561b7ce7ffff, [11, 22, 25, 28, 34, 37, 39, 41, 43, 52, 53, 56, 57, 58, 60, 61, 66, 67, 69, 70, 73, 74, 75, 77, 80, 81, 84, 85, 87, 88, 97, 98]),
  (0xccccccccccccccc57333333333333333, 0x2bc2bc2bc2bc2bc2f0af0af0af0af0af, [1, 18, 43, 44, 45, 65, 69, 77, 81, 83, 102, 105, 113])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_5_ok : batch130_5.all check130 = true := by decide

private def batch130_6 : List (Nat × Nat × List Nat) := [
  (0x78a4556001e55dd11561ffe5576b87f, 0xc9bdf891277e1751d45e046ddb8109b3, [17, 25, 29, 43, 47, 56, 57, 58, 60, 61, 66, 67, 68, 69, 72, 79, 86, 89, 90, 91, 95, 96, 98, 99, 101, 102, 104, 108, 109, 111, 115, 116, 118]),
  (0x437a2f4bdf5e7892db861410b42e84f7, 0x13d3f035266477057c47666d4fc0d0df, [111, 113, 118]),
  (0xb4cd2ae7a81fa862ad334bfffff, 0x680b33dd74dde1134510ccbfa7fff, [25, 30, 32, 33, 35, 38, 41, 42, 45, 49, 53, 54, 55, 56, 60, 62, 63, 64, 67, 74, 75, 77, 80, 82, 85, 89, 92]),
  (0x5601316e4c22ef3625cdfe57ffff, 0x620c190dae293d9f3ee7ffffff, [15, 16, 21, 23, 25, 26, 28, 29, 32, 34, 35, 38, 42, 44, 45, 51, 55, 56, 57, 59, 61, 67, 69, 70, 71, 72, 73, 78, 81])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_6_ok : batch130_6.all check130 = true := by decide

private def batch130_7 : List (Nat × Nat × List Nat) := [
  (0xe1886ceb84a89bd09bab78a327b9e3f, 0x24c65a96736fffffffffff, [2, 13, 19, 21, 22, 23, 25, 27, 28, 30, 33, 35, 39, 40, 44, 51, 54, 55, 56, 62, 63, 66, 67, 68, 69, 70, 74, 77, 78]),
  (0x1fbbee4e206d27ee3620881fffff, 0xb4eda5bf7554c94d35b355440969234b, [17, 18, 20, 22, 23, 31, 32, 51, 59, 62, 63, 64, 65, 67, 68, 69, 70, 72, 76, 78, 79, 80, 83, 85, 86, 92, 95, 96, 99, 101, 102, 103, 104, 105, 106]),
  (0xc47efae968aba5a2820773fffff, 0x16690a4d4abba71c688ab536bda65ff, [20, 21, 25, 40, 42, 45, 46, 48, 51, 53, 57, 63, 64, 67, 74, 77, 82, 83, 84, 87, 88, 89, 93, 95, 96, 97, 98]),
  (0x19c00edc8959d195bb123ff19ffff, 0x16fd69261bfb355c67154c809e6da5025, [10, 25, 26, 28, 32, 44, 48, 54, 63, 70, 73, 74, 77, 78, 80, 81, 86, 87, 88, 90, 92, 93, 94, 97, 98, 100, 101, 102, 104, 106, 109, 111])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_7_ok : batch130_7.all check130 = true := by decide

private def batch130_8 : List (Nat × Nat × List Nat) := [
  (0xdd9534c1f34d5913ffffffff, 0x13bb5cf3a756ce209bee325468c31488d, [22, 23, 25, 26, 39, 41, 43, 44, 48, 49, 50, 51, 55, 56, 58, 59, 60, 64, 65, 66, 68, 69, 70, 72, 76, 77, 86, 87, 88, 90, 91, 92]),
  (0x16f6cfa37b4a776f1c2446b484e832425, 0x197272150c7cc5f1c173073d5ec6c59f, [32, 50, 51, 56, 57, 60, 61, 63, 65, 66, 67, 71, 72, 74, 75, 76, 79, 86, 90, 91, 92, 96, 101, 103, 105, 106, 108, 113, 115, 116, 117, 118, 120, 121]),
  (0xf454d1b5bf2c7e354e072c0949d35743, 0x54d735de92da114c5357ffffff, [21, 28, 29, 32, 36, 38, 40, 41, 43, 44, 45, 47, 49, 52, 53, 54, 61, 62, 65, 67, 70, 71, 73, 77, 78, 80, 83, 85, 86, 87, 90, 94, 95, 98, 100]),
  (0x197a29128c5e40cab3f6173addae859f, 0x46e2ecb48a91d1dabb4b22e277fff, [15, 21, 22, 28, 36, 44, 45, 48, 49, 57, 61, 62, 66, 69, 75, 76, 77, 80, 81, 84, 85, 86, 88, 90, 93, 95, 96, 97, 100, 101, 102, 104, 106, 107, 108])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_8_ok : batch130_8.all check130 = true := by decide

private def batch130_9 : List (Nat × Nat × List Nat) := [
  (0x973045aa93209e1becdaa977cc5bff, 0x7338c46583330282fafcccf967738cc7, [67, 68, 74, 75, 80, 81, 85, 86, 87, 88, 89, 92, 94, 95, 97, 98, 100, 101, 102, 103, 104, 108, 114]),
  (0x7338c46583330282fafcccf967738cc7, 0x973045aa93209e1becdaa977cc5bff, [67, 68, 74, 75, 80, 81, 85, 86, 87, 88, 89, 92, 94, 95, 97, 98, 100, 101, 102, 103, 104, 108, 114]),
  (0x361dd052f1b4be955a0b49c2d7d11e4f, 0x17a85ffffffffffffff, [2, 5, 7, 9, 11, 14, 16, 17, 21, 30, 31, 32, 33, 36, 37, 38, 41, 42, 47, 49, 51, 52, 55, 58, 59, 60, 62, 63, 64, 67]),
  (0xb4eda5bf7554c94d35b355440969234b, 0x1fbbee4e206d27ee3620881fffff, [17, 18, 20, 22, 23, 31, 32, 51, 59, 62, 63, 64, 65, 67, 68, 69, 70, 72, 76, 78, 79, 80, 83, 85, 86, 92, 95, 96, 99, 101, 102, 103, 104, 105, 106])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_9_ok : batch130_9.all check130 = true := by decide

private def batch130_10 : List (Nat × Nat × List Nat) := [
  (0xcf3530d2cf4d3132cdcd3432d3cd4c33, 0xaaabffffffffffffff, [2, 3, 4, 7, 13, 20, 23, 24, 25, 30, 31, 32, 33, 34, 35, 37, 40, 41, 42, 45, 46, 47, 49, 50, 51, 52, 53, 54, 59, 60, 61, 62, 63, 68, 69]),
  (0x13bb5cf3a756ce209bee325468c31488d, 0xdd9534c1f34d5913ffffffff, [22, 23, 25, 26, 39, 41, 43, 44, 48, 49, 50, 51, 55, 56, 58, 59, 60, 64, 65, 66, 68, 69, 70, 72, 76, 77, 86, 87, 88, 90, 91, 92]),
  (0x1f8d6dda8ddbd1d0913a9125381fff, 0x1e7ef7541608f74b1cb443be5f5442061, [14, 21, 22, 30, 45, 48, 55, 56, 57, 60, 61, 65, 66, 67, 69, 73, 74, 75, 77, 79, 81, 83, 84, 89, 90, 92, 93, 96, 97, 101, 103, 105, 106, 109, 112, 113, 114, 115]),
  (0xf5128cf5128cf512dd433add433add43, 0xabfffffffffffffff, [3, 4, 7, 8, 10, 11, 13, 15, 16, 26, 29, 32, 35, 36, 37, 39, 40, 42, 43, 44, 47, 52, 54, 59])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_10_ok : batch130_10.all check130 = true := by decide

private def batch130_11 : List (Nat × Nat × List Nat) := [
  (0x4de2462dc4de2462e76e13712e76e137, 0x1a9fffffffffffffff, [1, 2, 7, 9, 10, 14, 15, 16, 18, 19, 21, 22, 23, 26, 29, 35, 42, 44, 46, 47, 49, 50, 51, 52, 54, 57, 58, 59, 61, 64]),
  (0x2cc18eddeadc6c572712a11239f32ff, 0xd38003a8333e4798760ccfa8fff8d3f, [8, 22, 26, 44, 49, 56, 57, 64, 68, 69, 70, 71, 73, 74, 77, 85, 86, 88, 89, 91, 92, 94, 96, 97, 99, 100, 106, 107, 108, 113, 115]),
  (0xd38003a8333e4798760ccfa8fff8d3f, 0x2cc18eddeadc6c572712a11239f32ff, [8, 22, 26, 44, 49, 56, 57, 64, 68, 69, 70, 71, 73, 74, 77, 85, 86, 88, 89, 91, 92, 94, 96, 97, 99, 100, 106, 107, 108, 113, 115]),
  (0x13db53db53db53db5490d490d490d490d, 0xd3fffffffffffffff, [1, 5, 7, 8, 9, 12, 17, 19, 21, 22, 23, 26, 27, 28, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 50, 56, 57, 59, 60, 62, 63, 66])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_11_ok : batch130_11.all check130 = true := by decide

private def batch130_12 : List (Nat × Nat × List Nat) := [
  (0x1afc1e1b53c1534eaa34d5f0d49e1f029, 0x39192c803de10ffb2d9d8ffffff, [23, 25, 31, 39, 43, 46, 47, 54, 55, 58, 61, 62, 63, 64, 67, 71, 72, 73, 74, 75, 77, 78, 80, 81, 84, 85, 87, 89, 100, 103]),
  (0x197272150c7cc5f1c173073d5ec6c59f, 0x16f6cfa37b4a776f1c2446b484e832425, [32, 50, 51, 56, 57, 60, 61, 63, 65, 66, 67, 71, 72, 74, 75, 76, 79, 86, 90, 91, 92, 96, 101, 103, 105, 106, 108, 113, 115, 116, 117, 118, 120, 121]),
  (0x4d68751e1d47a537ffffffff, 0xc9c7e4903f19b7e0499c0fdb6071b3f, [22, 25, 26, 28, 31, 34, 37, 40, 42, 43, 44, 45, 47, 48, 49, 51, 53, 54, 58, 61, 63, 74, 75, 76, 79, 82, 83, 84, 85, 86, 87]),
  (0x13d3f035266477057c47666d4fc0d0df, 0x437a2f4bdf5e7892db861410b42e84f7, [111, 113, 118])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_12_ok : batch130_12.all check130 = true := by decide

private def batch130_13 : List (Nat × Nat × List Nat) := [
  (0x19d9eaff8eac82fb2a3802a1919fff, 0xb464df1c64aac1a9f2ab671c13674bf, [13, 34, 37, 38, 40, 41, 42, 47, 52, 57, 61, 62, 64, 66, 68, 71, 73, 75, 80, 84, 86, 88, 90, 92, 93, 95, 96, 99, 101, 103, 104, 107, 108, 109]),
  (0x620c190dae293d9f3ee7ffffff, 0x5601316e4c22ef3625cdfe57ffff, [15, 16, 21, 23, 25, 26, 28, 29, 32, 34, 35, 38, 42, 44, 45, 51, 55, 56, 57, 59, 61, 67, 69, 70, 71, 72, 73, 78, 81]),
  (0x308efffe00023bcfffffffff, 0x7e50e484670dcab13c677b63d607ff, [14, 21, 22, 26, 27, 32, 33, 36, 40, 42, 43, 45, 47, 50, 52, 53, 54, 55, 57, 58, 61, 62, 64, 65, 68, 69, 70, 73, 75, 78, 80, 81, 82]),
  (0x220e0175c1f145fe3eefffffff, 0x3c73934396429d72c51af658f4d8c70f, [22, 31, 32, 35, 36, 42, 45, 48, 50, 54, 55, 56, 57, 60, 61, 62, 64, 66, 68, 70, 73, 74, 77, 79, 80, 82, 84, 85, 86, 88, 94, 95])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_13_ok : batch130_13.all check130 = true := by decide

private def batch130_14 : List (Nat × Nat × List Nat) := [
  (0x1535a534ab3222aaaaaaeeccab4d694d5, 0x78b54b87ffffffffffff, [1, 9, 13, 24, 25, 26, 28, 30, 31, 35, 37, 41, 42, 43, 48, 50, 54, 56, 60, 67, 70, 73, 77]),
  (0x14c5dc4d54c5dc4d55371173553711735, 0x31cfffffffffffffff, [2, 3, 5, 6, 7, 10, 14, 16, 19, 20, 23, 26, 29, 31, 32, 33, 34, 35, 36, 37, 40, 41, 43, 45, 50, 51, 52, 54, 56, 59, 63, 64, 66, 68]),
  (0x154cc45dddc44cd555533771111773355, 0x301fcffffffffffffff, [5, 10, 20, 21, 22, 23, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 43, 44, 47, 49, 51, 54, 58, 60, 63, 70]),
  (0x24c65a96736fffffffffff, 0xe1886ceb84a89bd09bab78a327b9e3f, [2, 13, 19, 21, 22, 23, 25, 27, 28, 30, 33, 35, 39, 40, 44, 51, 54, 55, 56, 62, 63, 66, 67, 68, 69, 70, 74, 77, 78])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_14_ok : batch130_14.all check130 = true := by decide

private def batch130_15 : List (Nat × Nat × List Nat) := [
  (0x1554cd5dddd4cd5555553351111533555, 0x3031cfcfffffffffffff, [1, 5, 11, 15, 16, 18, 19, 26, 27, 28, 29, 34, 35, 36, 37, 40, 41, 42, 43, 52, 55, 58, 60, 63, 68, 72, 76]),
  (0x15553555dd55355555554d5511554d555, 0xcccd3333ffffffffffff, [1, 2, 9, 13, 17, 20, 24, 25, 27, 29, 32, 33, 35, 36, 38, 39, 42, 46, 47, 48, 49, 51, 52, 55, 58, 60, 62, 63, 68, 72, 78]),
  (0x3fffdfffc0001ffff00010000ffff, 0x199999998cccd3332cccd333399999999, [16, 19, 20, 21, 24, 25, 26, 28, 29, 30, 34, 38, 53, 56, 57, 60, 61, 64, 67, 70, 80, 85, 89, 100, 103, 104, 105, 107, 108, 111]),
  (0x199999998cccd3332cccd333399999999, 0x3fffdfffc0001ffff00010000ffff, [16, 19, 20, 21, 24, 25, 26, 28, 29, 30, 34, 38, 53, 56, 57, 60, 61, 64, 67, 70, 80, 85, 89, 100, 103, 104, 105, 107, 108, 111])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_15_ok : batch130_15.all check130 = true := by decide

private def batch130_16 : List (Nat × Nat × List Nat) := [
  (0x1d982f991ffffffffffff, 0x107d84e99b996bd7e050a59899a37907d, [18, 21, 22, 24, 27, 29, 31, 32, 33, 36, 39, 41, 43, 44, 45, 46, 47, 51, 54, 55, 57, 59, 62, 63, 64, 65, 66, 71, 75, 76, 77]),
  (0xcccd3333ffffffffffff, 0x15553555dd55355555554d5511554d555, [1, 2, 9, 13, 17, 20, 24, 25, 27, 29, 32, 33, 35, 36, 38, 39, 42, 46, 47, 48, 49, 51, 52, 55, 58, 60, 62, 63, 68, 72, 78]),
  (0xae92da2bffffffffffff, 0xd0079516b4ad67ae28652b4a5d587fd3, [10, 22, 23, 24, 28, 32, 35, 37, 38, 41, 43, 45, 46, 47, 50, 54, 55, 56, 59, 62, 63, 64, 65, 69, 72, 76, 77]),
  (0x78b54b87ffffffffffff, 0x1535a534ab3222aaaaaaeeccab4d694d5, [1, 9, 13, 24, 25, 26, 28, 30, 31, 35, 37, 41, 42, 43, 48, 50, 54, 56, 60, 67, 70, 73, 77])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_16_ok : batch130_16.all check130 = true := by decide

private def batch130_17 : List (Nat × Nat × List Nat) := [
  (0x3031cfcfffffffffffff, 0x1554cd5dddd4cd5555553351111533555, [1, 5, 11, 15, 16, 18, 19, 26, 27, 28, 29, 34, 35, 36, 37, 40, 41, 42, 43, 52, 55, 58, 60, 63, 68, 72, 76]),
  (0x32aacffffffffffffff, 0x14a50ef89660c11d551df3e65b823d6b5, [3, 8, 9, 14, 16, 19, 20, 21, 24, 25, 26, 27, 28, 31, 33, 35, 36, 38, 41, 42, 43, 46, 47, 49, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 64, 67, 68, 70]),
  (0x301fcffffffffffffff, 0x154cc45dddc44cd555533771111773355, [5, 10, 20, 21, 22, 23, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 43, 44, 47, 49, 51, 54, 58, 60, 63, 70]),
  (0x17a85ffffffffffffff, 0x361dd052f1b4be955a0b49c2d7d11e4f, [2, 5, 7, 9, 11, 14, 16, 17, 21, 30, 31, 32, 33, 36, 37, 38, 41, 42, 47, 49, 51, 52, 55, 58, 59, 60, 62, 63, 64, 67])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_17_ok : batch130_17.all check130 = true := by decide

private def batch130_18 : List (Nat × Nat × List Nat) := [
  (0xaaabffffffffffffff, 0xcf3530d2cf4d3132cdcd3432d3cd4c33, [2, 3, 4, 7, 13, 20, 23, 24, 25, 30, 31, 32, 33, 34, 35, 37, 40, 41, 42, 45, 46, 47, 49, 50, 51, 52, 53, 54, 59, 60, 61, 62, 63, 68, 69]),
  (0x5997ffffffffffffff, 0xd231631d0fc06a56a7f03d1ce5ced3f, [3, 5, 6, 7, 8, 11, 12, 14, 19, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 39, 40, 42, 45, 46, 47, 50, 52, 53, 55, 57, 59, 60, 61]),
  (0x31cfffffffffffffff, 0x14c5dc4d54c5dc4d55371173553711735, [2, 3, 5, 6, 7, 10, 14, 16, 19, 20, 23, 26, 29, 31, 32, 33, 34, 35, 36, 37, 40, 41, 43, 45, 50, 51, 52, 54, 56, 59, 63, 64, 66, 68]),
  (0x1a9fffffffffffffff, 0x4de2462dc4de2462e76e13712e76e137, [1, 2, 7, 9, 10, 14, 15, 16, 18, 19, 21, 22, 23, 26, 29, 35, 42, 44, 46, 47, 49, 50, 51, 52, 54, 57, 58, 59, 61, 64])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_18_ok : batch130_18.all check130 = true := by decide

private def batch130_19 : List (Nat × Nat × List Nat) := [
  (0xd3fffffffffffffff, 0x13db53db53db53db5490d490d490d490d, [1, 5, 7, 8, 9, 12, 17, 19, 21, 22, 23, 26, 27, 28, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 50, 56, 57, 59, 60, 62, 63, 66]),
  (0xabfffffffffffffff, 0xf5128cf5128cf512dd433add433add43, [3, 4, 7, 8, 10, 11, 13, 15, 16, 26, 29, 32, 35, 36, 37, 39, 40, 42, 43, 44, 47, 52, 54, 59])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch130_19_ok : batch130_19.all check130 = true := by decide

def cases130 : List (Nat × Nat × List Nat) :=
  batch130_0 ++
  batch130_1 ++
  batch130_2 ++
  batch130_3 ++
  batch130_4 ++
  batch130_5 ++
  batch130_6 ++
  batch130_7 ++
  batch130_8 ++
  batch130_9 ++
  batch130_10 ++
  batch130_11 ++
  batch130_12 ++
  batch130_13 ++
  batch130_14 ++
  batch130_15 ++
  batch130_16 ++
  batch130_17 ++
  batch130_18 ++
  batch130_19

theorem certificates130 : cases130.all (fun (s,t,ks) =>
    certified 130 (s ^^^ (s &&& t)) (s &&& t) ks) = true := by
  change cases130.all check130 = true
  simp only [cases130, List.all_append,
    batch130_0_ok, batch130_1_ok, batch130_2_ok, batch130_3_ok,
    batch130_4_ok, batch130_5_ok, batch130_6_ok, batch130_7_ok,
    batch130_8_ok, batch130_9_ok, batch130_10_ok, batch130_11_ok,
    batch130_12_ok, batch130_13_ok, batch130_14_ok, batch130_15_ok,
    batch130_16_ok, batch130_17_ok, batch130_18_ok, batch130_19_ok, Bool.and_self]

theorem excluded130 (s t : Nat) (ks : List Nat)
    (h : (s,t,ks) ∈ cases130) (x : Bits) :
    ¬Golay.complementary 130 (sparse (s ^^^ (s &&& t)) 0 x)
      (sparse (s &&& t) 130 x) := by
  exact rejection _ _ _ _ (List.all_eq_true.mp certificates130 _ h) x

theorem no_binary_pair130 (s t : Nat) (ks : List Nat)
    (h : (s,t,ks) ∈ cases130) (x y : Golay.Row)
    (hx : Golay.binary 130 x) (hy : Golay.binary 130 y)
    (hs : ∀ i, i<130 → s.testBit i = decide (x i=y i))
    (ht : ∀ i, i<130 → t.testBit i = decide (x i=y (129-i))) :
    ¬Golay.complementary 130 x y :=
  reject_original 130 (by decide) s t ks (List.all_eq_true.mp certificates130 _ h)
    x y hx hy hs ht

#print axioms no_binary_pair130

#print axioms excluded130
end SignParity
