import SignParity

namespace SignParity

-- BEGIN GENERATED CERTIFICATES

set_option Elab.async false

private def check122 : Nat × Nat × List Nat → Bool := fun (s,t,ks) =>
  certified 122 (s ^^^ (s &&& t)) (s &&& t) ks

private def batch122_0 : List (Nat × Nat × List Nat) := [
  (0x293e1d21f4f0d553c341ed1e0daff, 0x9ae55aed2295629bfffffff, [15, 18, 27, 29, 31, 32, 35, 37, 40, 41, 42, 44, 48, 49, 52, 53, 54, 55, 57, 58, 61, 62, 64, 66, 67, 68, 70, 74, 75, 76, 77, 79, 81, 82]),
  (0x1da1244ca56b376de91ffffff, 0x9d939467764afda902b6446758d91b, [6, 9, 20, 24, 32, 47, 48, 51, 53, 54, 55, 60, 65, 68, 69, 73, 74, 75, 76, 83, 84, 85, 86, 88, 89, 90]),
  (0x6bec1f80416cfd0325f7f81f20a7f, 0x89ffb1c801bbfffffffff, [17, 19, 21, 24, 26, 29, 33, 35, 36, 38, 39, 42, 45, 55, 59, 61, 62, 63, 66, 68, 69, 73, 76]),
  (0x33f2826c85a0a4ab6be97b26fac0cf, 0x54434f98d9939834f757fffff, [17, 25, 27, 29, 35, 38, 45, 49, 53, 55, 57, 58, 59, 60, 63, 64, 67, 69, 73, 75, 76, 80, 81, 82, 83, 93])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_0_ok : batch122_0.all check122 = true := by decide

private def batch122_1 : List (Nat × Nat × List Nat) := [
  (0x4735a8729feb5994a01ac7a94c77f, 0x103b7d8e0abe39048fdffffff, [11, 18, 21, 25, 28, 32, 33, 37, 40, 41, 46, 47, 50, 52, 53, 56, 57, 59, 60, 61, 62, 69, 73, 77, 79, 81, 82, 84, 85, 86, 87, 88]),
  (0x3834ee33239d18ecce234f8ffff, 0x93d0dd358b1b5a56949cb94d13d0db, [65, 68, 71, 72, 73, 74, 78, 82, 84, 87, 90, 91, 92, 97, 100, 102]),
  (0xc1375ad8f38eb1ca38c392944df3f, 0x156cf3b5ee08a28abaebbe2148c3255, [15, 54, 58, 60, 63, 64, 68, 69, 70, 71, 75, 80, 88, 89, 90, 92, 93, 96, 97, 99, 100, 101, 107, 110, 112]),
  (0xf8854de199e1357b83ffffff, 0x1ac02a36e74defc5702134624eaff29, [15, 20, 26, 34, 36, 39, 41, 42, 45, 51, 54, 55, 58, 67, 68, 70, 71, 73, 74, 76, 77, 79, 86, 89, 93, 94])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_1_ok : batch122_1.all check122 = true := by decide

private def batch122_2 : List (Nat × Nat × List Nat) := [
  (0x12c83f6c74a26a7e06a6eb47240fb2d, 0x1bc284d37af09fffffffff, [7, 16, 18, 19, 22, 23, 30, 32, 35, 39, 40, 41, 44, 49, 50, 54, 57, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 71, 76]),
  (0x1b03cbd962e590b0fc9ffffff, 0x1552e989021e033e0cfe1efdb9a2d55, [32, 33, 36, 37, 43, 45, 47, 48, 49, 50, 51, 57, 59, 62, 63, 65, 66, 67, 69, 71, 72, 73, 77, 79, 80, 81, 85, 89, 90]),
  (0x9200865b8e3ac8abb28e38967bfedb, 0x385a28d3ae978fffffffff, [17, 19, 24, 26, 30, 32, 33, 36, 38, 39, 41, 42, 48, 49, 50, 51, 52, 53, 56, 57, 58, 64, 67, 69, 70, 71, 72, 80]),
  (0x11088cf30543c570f57cc33bbddff, 0x3c3c3c3cfc5a5067d697030f0f0f0f, [3, 4, 11, 12, 13, 26, 29, 36, 38, 48, 49, 51, 55, 56, 57, 61, 62, 65, 67, 70, 75, 79, 81, 87, 91, 92, 96, 98, 99, 100, 105, 107])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_2_ok : batch122_2.all check122 = true := by decide

private def batch122_3 : List (Nat × Nat × List Nat) := [
  (0x12b8cfd91d90338adfffffff, 0x24d35841bcced2d23309f794d36ff, [18, 22, 25, 34, 36, 37, 38, 42, 44, 45, 48, 50, 51, 54, 55, 59, 61, 63, 64, 65, 68, 69, 72, 75, 76, 80, 81, 82, 84]),
  (0x160ac26e973d0c5a26f2be5ffff, 0xd006c5f46e5017e05fd62741727fd3, [29, 38, 43, 45, 46, 51, 53, 58, 59, 61, 66, 69, 71, 72, 75, 76, 79, 81, 82, 83, 88, 92, 94, 95, 98, 99, 102]),
  (0x941c1c920575721ec5457edb1f1f5b, 0x7252507e63b3be5608c8e607d6d6c7, [6, 10, 18, 22, 26, 33, 41, 49, 50, 53, 54, 57, 62, 72, 75, 78, 84, 86, 87, 88, 95, 96, 99, 100, 102, 103, 110, 115, 116]),
  (0x1af8f8dac41919c5719d9f729383829, 0x1c94941d720205557efec51f5b5b1f, [18, 22, 26, 33, 37, 41, 42, 49, 70, 74, 86, 88, 90, 92, 95, 96, 102, 103, 112, 114])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_3_ok : batch122_3.all check122 = true := by decide

private def batch122_4 : List (Nat × Nat × List Nat) := [
  (0xf4740f90688f29ac3ba7d83f4743f, 0x21892f542db9efffffffff, [5, 7, 16, 26, 27, 30, 31, 35, 42, 46, 48, 49, 50, 51, 52, 53, 54, 57, 58, 59, 60, 61, 62, 63, 66, 74, 75, 76, 77]),
  (0x16562f11ac54aa4e36ab5729dc2e565, 0x35d5ecde2e1321514fffffff, [15, 19, 20, 22, 27, 29, 30, 31, 34, 37, 39, 41, 43, 44, 46, 48, 50, 52, 53, 57, 59, 60, 62, 64, 66, 71, 72, 73, 74, 75, 77, 78, 79, 83, 85, 87, 89, 92]),
  (0x6ea1cb9a942623e0ee6f5a98b1ea27, 0x2e85311dcd7a2fffffffff, [6, 25, 26, 28, 29, 30, 32, 35, 39, 42, 43, 44, 46, 48, 49, 50, 52, 58, 59, 61, 62, 63, 64, 65, 66, 67, 69, 71, 74, 75, 76, 79, 80]),
  (0x158d6f7928793fda900d87ad8425395, 0x184da9fba937256c4da881a9379ff, [12, 17, 20, 36, 43, 47, 50, 53, 55, 56, 58, 61, 63, 66, 73, 74, 75, 76, 78, 82, 84, 86, 89, 91, 93, 95, 97, 98, 101, 102, 104, 107])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_4_ok : batch122_4.all check122 = true := by decide

private def batch122_5 : List (Nat × Nat × List Nat) := [
  (0x98ef7af9f91bef98209d818284239b, 0x17a85fffffffffffff, [11, 13, 19, 20, 21, 22, 27, 28, 29, 30, 31, 34, 36, 37, 38, 39, 40, 44, 48, 53, 55, 56, 57, 58, 59, 61, 62, 65, 66]),
  (0x3cc0a7634574e46bf30ffffff, 0x86f394af56510256fdd6542b58c27b, [13, 18, 22, 24, 25, 34, 39, 43, 47, 50, 51, 52, 54, 55, 64, 65, 66, 67, 69, 70, 74, 75, 76, 77, 79, 81, 84, 89, 91, 92]),
  (0x11c7027ce306fc71dfffffff, 0x1e2ef6eeaf23bc6708ec2a22422e1f, [17, 29, 30, 31, 34, 36, 37, 39, 41, 42, 46, 48, 50, 54, 55, 57, 58, 62, 63, 67, 72, 74, 76, 77, 78, 79, 81, 84, 86]),
  (0x86f394af56510256fdd6542b58c27b, 0x3cc0a7634574e46bf30ffffff, [13, 18, 22, 24, 25, 34, 39, 43, 47, 50, 51, 52, 54, 55, 64, 65, 66, 67, 69, 70, 74, 75, 76, 77, 79, 81, 84, 89, 91, 92])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_5_ok : batch122_5.all check122 = true := by decide

private def batch122_6 : List (Nat × Nat × List Nat) := [
  (0x839a3c19dc39e2aae18f119f0e98fb, 0x2f09bc2ffffffffffff, [3, 5, 9, 13, 20, 22, 26, 30, 31, 33, 34, 35, 37, 39, 40, 41, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 58, 60, 62, 63, 65, 67, 69, 70]),
  (0x1a6bc38a74fc232d2cef0346b8f0a69, 0x751d47ffffffffffff, [3, 4, 10, 16, 17, 19, 24, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 38, 41, 42, 43, 48, 51, 52, 55, 56, 58, 59, 62, 64, 65, 66, 69]),
  (0x984c5bcc7db9a89ba989073097379b, 0x1785012aadfd785ffffffff, [26, 30, 32, 38, 45, 46, 48, 49, 50, 53, 55, 60, 61, 62, 63, 66, 68, 69, 71, 73, 74, 77, 80, 81, 82]),
  (0x54434f98d9939834f757fffff, 0x33f2826c85a0a4ab6be97b26fac0cf, [17, 25, 27, 29, 35, 38, 45, 49, 53, 55, 57, 58, 59, 60, 63, 64, 67, 69, 73, 75, 76, 80, 81, 82, 83, 93])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_6_ok : batch122_6.all check122 = true := by decide

private def batch122_7 : List (Nat × Nat × List Nat) := [
  (0x68b391190b8806667fb8bd9dd8cba7, 0x4e1ab41f4a9e37ffffffff, [16, 25, 32, 33, 34, 36, 38, 40, 46, 48, 49, 51, 53, 55, 59, 61, 64, 67, 68, 73, 76, 78, 79, 83]),
  (0x11963707b2c87c4e59dffffff, 0x20a42a1fb6b0a867abca481eaf6bef, [13, 24, 26, 29, 34, 36, 40, 45, 48, 49, 55, 56, 59, 61, 62, 63, 65, 71, 72, 75, 77, 78, 79, 82, 84, 85, 86, 89, 90, 91, 92]),
  (0x881cb99f6adae9a292a4198b1fbbf, 0x21da91effffffffffff, [9, 13, 14, 15, 18, 19, 21, 22, 25, 28, 30, 31, 34, 35, 39, 41, 43, 44, 45, 46, 51, 53, 54, 56, 58, 60, 61, 66]),
  (0x1e2ef6eeaf23bc6708ec2a22422e1f, 0x11c7027ce306fc71dfffffff, [17, 29, 30, 31, 34, 36, 37, 39, 41, 42, 46, 48, 50, 54, 55, 57, 58, 62, 63, 67, 72, 74, 76, 77, 78, 79, 81, 84, 86])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_7_ok : batch122_7.all check122 = true := by decide

private def batch122_8 : List (Nat × Nat × List Nat) := [
  (0x3973cf6e61950fe03d59e62430c58f, 0x3354cfffffffffffff, [3, 8, 9, 10, 15, 17, 18, 22, 23, 26, 27, 32, 33, 34, 35, 36, 39, 40, 43, 48, 49, 50, 52, 56, 57, 58, 59, 60, 61, 62, 64]),
  (0x1ac02a36e74defc5702134624eaff29, 0xf8854de199e1357b83ffffff, [15, 20, 26, 34, 36, 39, 41, 42, 45, 51, 54, 55, 58, 67, 68, 70, 71, 73, 74, 76, 77, 79, 86, 89, 93, 94]),
  (0x8d90991de6e98579a2611d9bd93bf, 0x20ef3fc2ed3f16aa5c0d22f00c23ef, [105, 106, 109]),
  (0xc38296053d6b0b54bca50d7e5af8f3, 0xa247e076ebffffffffff, [11, 14, 16, 17, 19, 23, 32, 36, 38, 39, 40, 41, 45, 46, 49, 52, 53, 54, 55, 57, 58, 59, 64, 68, 70, 76])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_8_ok : batch122_8.all check122 = true := by decide

private def batch122_9 : List (Nat × Nat × List Nat) := [
  (0x24d35841bcced2d23309f794d36ff, 0x12b8cfd91d90338adfffffff, [18, 22, 25, 34, 36, 37, 38, 42, 44, 45, 48, 50, 51, 54, 55, 59, 61, 63, 64, 65, 68, 69, 72, 75, 76, 80, 81, 82, 84]),
  (0x7d91188c3eef67a864220f3b9dd907, 0x965bfffffffffffff, [2, 7, 11, 13, 14, 15, 16, 20, 21, 22, 26, 30, 33, 36, 37, 40, 41, 43, 47, 49, 51, 52, 55, 57, 58, 59, 60, 61, 64]),
  (0xd26c16ef04e34cd334e37c225f26d3, 0x29affffffffffffff, [2, 3, 4, 5, 6, 9, 11, 13, 14, 15, 17, 20, 23, 25, 26, 27, 29, 32, 35, 36, 37, 40, 41, 44, 47, 48, 51, 57, 60]),
  (0x1552e989021e033e0cfe1efdb9a2d55, 0x1b03cbd962e590b0fc9ffffff, [32, 33, 36, 37, 43, 45, 47, 48, 49, 50, 51, 57, 59, 62, 63, 65, 66, 67, 69, 71, 72, 73, 77, 79, 80, 81, 85, 89, 90])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_9_ok : batch122_9.all check122 = true := by decide

private def batch122_10 : List (Nat × Nat × List Nat) := [
  (0x7482f7309195666559dbcc42fb47f, 0x69cbfa152b52d4ad5e80b1a7fff, [6, 15, 20, 21, 23, 25, 28, 30, 47, 50, 55, 56, 58, 59, 61, 64, 66, 68, 70, 71, 72, 77, 81, 82, 90, 91, 93, 94, 97, 99]),
  (0xb5da236f0f2d8e56392c3c24ee914b, 0xb3f2c2a3067ceaf2c0cbfffff, [10, 21, 22, 23, 25, 26, 30, 33, 53, 55, 57, 58, 60, 62, 63, 64, 65, 68, 69, 70, 72, 73, 76, 77, 78, 81, 82, 84, 85, 86, 88, 89, 90, 91, 93, 97]),
  (0x9d939467764afda902b6446758d91b, 0x1da1244ca56b376de91ffffff, [6, 9, 20, 24, 32, 47, 48, 51, 53, 54, 55, 60, 65, 68, 69, 73, 74, 75, 76, 83, 84, 85, 86, 88, 89, 90]),
  (0x70a456fbeeddb165c9122082576bc7, 0xb54bfffffffffffff, [1, 3, 6, 9, 12, 13, 21, 22, 25, 26, 27, 30, 32, 33, 34, 38, 39, 43, 44, 47, 48, 49, 51, 52, 53, 54, 56, 57, 58, 61])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_10_ok : batch122_10.all check122 = true := by decide

private def batch122_11 : List (Nat × Nat × List Nat) := [
  (0x106fa240c5e538867b8d6173f6e827d, 0xfd5b51ee32ce21d49503fffff, [7, 17, 22, 32, 33, 35, 43, 46, 48, 51, 60, 63, 64, 70, 71, 76, 78, 79, 80, 81, 83, 84, 85, 86, 88, 90, 91, 92, 94, 95]),
  (0x1398ca573641825656f9f64c56b398d, 0xd1d3fffffffffffff, [2, 3, 4, 7, 9, 11, 15, 16, 19, 21, 22, 23, 25, 27, 30, 31, 33, 34, 36, 37, 38, 39, 42, 43, 46, 47, 50, 51, 52, 53, 56, 57, 59, 62, 63, 64, 66]),
  (0x3fb8fb9174002fff45d883880fff, 0x41c456f6dcab7de104ab12425771f7, [18, 22, 47, 59, 61, 62, 64, 66, 67, 68, 69, 75, 77, 84, 85, 86, 88, 90, 96, 97, 99, 101, 105, 106]),
  (0x1e225b2dc61552d55e712c96ee1ff, 0x156a0c4607cdc1e561f1307e773ea55, [6, 30, 39, 49, 55, 57, 58, 59, 61, 62, 68, 70, 71, 73, 74, 76, 79, 85, 88, 89, 90, 93, 94, 97, 105, 111])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_11_ok : batch122_11.all check122 = true := by decide

private def batch122_12 : List (Nat × Nat × List Nat) := [
  (0x103b7d8e0abe39048fdffffff, 0x4735a8729feb5994a01ac7a94c77f, [11, 18, 21, 25, 28, 32, 33, 37, 40, 41, 46, 47, 50, 52, 53, 56, 57, 59, 60, 61, 62, 69, 73, 77, 79, 81, 82, 84, 85, 86, 87, 88]),
  (0x93d0dd358b1b5a56949cb94d13d0db, 0x3834ee33239d18ecce234f8ffff, [65, 68, 71, 72, 73, 74, 78, 82, 84, 87, 90, 91, 92, 97, 100, 102]),
  (0x35d5ecde2e1321514fffffff, 0x16562f11ac54aa4e36ab5729dc2e565, [15, 19, 20, 22, 27, 29, 30, 31, 34, 37, 39, 41, 43, 44, 46, 48, 50, 52, 53, 57, 59, 60, 62, 64, 66, 71, 72, 73, 74, 75, 77, 78, 79, 83, 85, 87, 89, 92]),
  (0xbd5d746e2745150bfffffff, 0x408efb61ce68bce30ba631e4823bf7, [14, 15, 16, 17, 23, 29, 36, 37, 38, 40, 42, 47, 59, 60, 62, 67, 69, 74, 76, 77, 80, 82, 85, 86, 88])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_12_ok : batch122_12.all check122 = true := by decide

private def batch122_13 : List (Nat × Nat × List Nat) := [
  (0x3d56be0d3e0a550ffffffff, 0x190804cc1ab6dd3e0d124a9f337fbd9, [23, 27, 28, 30, 32, 34, 35, 37, 38, 40, 43, 47, 48, 49, 52, 54, 58, 62, 64, 66, 68, 70, 72, 73, 75, 77, 80, 85, 87]),
  (0xf6a7874c21f6c1f241ef34786a43f, 0x1864364f679ffffffffff, [11, 17, 18, 21, 23, 26, 28, 31, 33, 41, 44, 46, 47, 48, 49, 51, 53, 56, 57, 58, 60, 65, 66, 71, 73, 74]),
  (0xd006c5f46e5017e05fd62741727fd3, 0x160ac26e973d0c5a26f2be5ffff, [29, 38, 43, 45, 46, 51, 53, 58, 59, 61, 66, 69, 71, 72, 75, 76, 79, 81, 82, 83, 88, 92, 94, 95, 98, 99, 102]),
  (0x3cd65aa10989d55551b9bdea96530f, 0x1be3d1feb6f5424a01d0e09ffff, [16, 18, 21, 29, 30, 41, 43, 47, 50, 51, 53, 55, 56, 60, 64, 70, 75, 76, 77, 78, 79, 80, 82, 84, 86, 88, 91, 94, 95, 98])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_13_ok : batch122_13.all check122 = true := by decide

private def batch122_14 : List (Nat × Nat × List Nat) := [
  (0x20a42a1fb6b0a867abca481eaf6bef, 0x11963707b2c87c4e59dffffff, [13, 24, 26, 29, 34, 36, 40, 45, 48, 49, 55, 56, 59, 61, 62, 63, 65, 71, 72, 75, 77, 78, 79, 82, 84, 85, 86, 89, 90, 91, 92]),
  (0x1626b1d60c67e71d1c60673e51ca6e5, 0xc9167e6a3d769a450ea6065db3ff, [15, 25, 38, 43, 45, 55, 70, 71, 72, 76, 77, 78, 79, 84, 85, 86, 87, 91, 93, 94, 95, 97, 98, 104, 105, 110]),
  (0x156cf3b5ee08a28abaebbe2148c3255, 0xc1375ad8f38eb1ca38c392944df3f, [15, 54, 58, 60, 63, 64, 68, 69, 70, 71, 75, 80, 88, 89, 90, 92, 93, 96, 97, 99, 100, 101, 107, 110, 112]),
  (0x2aca2271786785c6eeb2afffff, 0x30440219802de12ff99eff77cfff, [12, 24, 26, 30, 34, 37, 40, 41, 42, 43, 47, 48, 49, 50, 51, 53, 54, 55, 56, 61, 63, 64, 71, 73, 74, 75, 76, 78, 81, 83, 84, 86, 87, 88])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_14_ok : batch122_14.all check122 = true := by decide

private def batch122_15 : List (Nat × Nat × List Nat) := [
  (0x156a0c4607cdc1e561f1307e773ea55, 0x1e225b2dc61552d55e712c96ee1ff, [6, 30, 39, 49, 55, 57, 58, 59, 61, 62, 68, 70, 71, 73, 74, 76, 79, 85, 88, 89, 90, 93, 94, 97, 105, 111]),
  (0x1aa126ea193a2a7a86ae8d9ea26dea9, 0x735ae9a294c7fffffffff, [1, 19, 23, 27, 30, 32, 35, 36, 37, 38, 40, 43, 46, 47, 49, 50, 51, 52, 53, 54, 62, 64, 69, 71, 77, 80]),
  (0x1be3d1feb6f5424a01d0e09ffff, 0x3cd65aa10989d55551b9bdea96530f, [16, 18, 21, 29, 30, 41, 43, 47, 50, 51, 53, 55, 56, 60, 64, 70, 75, 76, 77, 78, 79, 80, 82, 84, 86, 88, 91, 94, 95, 98]),
  (0x184da9fba937256c4da881a9379ff, 0x158d6f7928793fda900d87ad8425395, [12, 17, 20, 36, 43, 47, 50, 53, 55, 56, 58, 61, 63, 66, 73, 74, 75, 76, 78, 82, 84, 86, 89, 91, 93, 95, 97, 98, 101, 102, 104, 107])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_15_ok : batch122_15.all check122 = true := by decide

private def batch122_16 : List (Nat × Nat × List Nat) := [
  (0x20ef3fc2ed3f16aa5c0d22f00c23ef, 0x8d90991de6e98579a2611d9bd93bf, [105, 106, 109]),
  (0x3c3c3c3cfc5a5067d697030f0f0f0f, 0x11088cf30543c570f57cc33bbddff, [3, 4, 11, 12, 13, 26, 29, 36, 38, 48, 49, 51, 55, 56, 57, 61, 62, 65, 67, 70, 75, 79, 81, 87, 91, 92, 96, 98, 99, 100, 105, 107]),
  (0xa0728e9e1d322da92ecd1e1a3ac7eb, 0xf92d83ffffffffffff, [4, 9, 15, 16, 17, 19, 20, 21, 22, 24, 27, 29, 32, 34, 35, 38, 40, 41, 42, 43, 45, 46, 47, 48, 50, 51, 54, 55, 56, 58, 59, 60, 63, 66]),
  (0x408efb61ce68bce30ba631e4823bf7, 0xbd5d746e2745150bfffffff, [14, 15, 16, 17, 23, 29, 36, 37, 38, 40, 42, 47, 59, 60, 62, 67, 69, 74, 76, 77, 80, 82, 85, 86, 88])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_16_ok : batch122_16.all check122 = true := by decide

private def batch122_17 : List (Nat × Nat × List Nat) := [
  (0x13a65e4b5838dd99138f94b61668df, 0x539e656618d7fffffffff, [10, 13, 20, 24, 26, 27, 28, 30, 31, 32, 36, 37, 40, 41, 42, 43, 45, 46, 47, 50, 52, 53, 54, 56, 57, 58, 59, 62, 65, 67, 69, 72, 76, 77]),
  (0x30440219802de12ff99eff77cfff, 0x2aca2271786785c6eeb2afffff, [12, 24, 26, 30, 34, 37, 40, 41, 42, 43, 47, 48, 49, 50, 51, 53, 54, 55, 56, 61, 63, 64, 71, 73, 74, 75, 76, 78, 81, 83, 84, 86, 87, 88]),
  (0xa79d7a23c9a1f81f81e9b0ee85186b, 0x2d165d2ffffffffffff, [67, 68, 70]),
  (0x9ae55aed2295629bfffffff, 0x293e1d21f4f0d553c341ed1e0daff, [15, 18, 27, 29, 31, 32, 35, 37, 40, 41, 42, 44, 48, 49, 52, 53, 54, 55, 57, 58, 61, 62, 64, 66, 67, 68, 70, 74, 75, 76, 77, 79, 81, 82])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_17_ok : batch122_17.all check122 = true := by decide

private def batch122_18 : List (Nat × Nat × List Nat) := [
  (0x52aaa4f6147cd8d393075e436aaad7, 0x348af1c2bb4ffffffffff, [1, 9, 22, 23, 28, 30, 31, 32, 36, 39, 40, 41, 42, 45, 47, 48, 49, 53, 54, 57, 58, 60, 63, 64, 67, 71, 73, 77, 78]),
  (0x1785012aadfd785ffffffff, 0x984c5bcc7db9a89ba989073097379b, [26, 30, 32, 38, 45, 46, 48, 49, 50, 53, 55, 60, 61, 62, 63, 66, 68, 69, 71, 73, 74, 77, 80, 81, 82]),
  (0x41c456f6dcab7de104ab12425771f7, 0x3fb8fb9174002fff45d883880fff, [18, 22, 47, 59, 61, 62, 64, 66, 67, 68, 69, 75, 77, 84, 85, 86, 88, 90, 96, 97, 99, 101, 105, 106]),
  (0x1c94941d720205557efec51f5b5b1f, 0x1af8f8dac41919c5719d9f729383829, [18, 22, 26, 33, 37, 41, 42, 49, 70, 74, 86, 88, 90, 92, 95, 96, 102, 103, 112, 114])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_18_ok : batch122_18.all check122 = true := by decide

private def batch122_19 : List (Nat × Nat × List Nat) := [
  (0x7252507e63b3be5608c8e607d6d6c7, 0x941c1c920575721ec5457edb1f1f5b, [6, 10, 18, 22, 26, 33, 41, 49, 50, 53, 54, 57, 62, 72, 75, 78, 84, 86, 87, 88, 95, 96, 99, 100, 102, 103, 110, 115, 116]),
  (0xc9167e6a3d769a450ea6065db3ff, 0x1626b1d60c67e71d1c60673e51ca6e5, [15, 25, 38, 43, 45, 55, 70, 71, 72, 76, 77, 78, 79, 84, 85, 86, 87, 91, 93, 94, 95, 97, 98, 104, 105, 110]),
  (0x4e27037425826d26f96f44fc6e37f, 0x20fa83effffffffffff, [5, 7, 10, 11, 13, 18, 19, 21, 22, 23, 26, 28, 29, 31, 33, 34, 37, 38, 41, 42, 47, 48, 62, 63, 64, 65]),
  (0xb3f2c2a3067ceaf2c0cbfffff, 0xb5da236f0f2d8e56392c3c24ee914b, [10, 21, 22, 23, 25, 26, 30, 33, 53, 55, 57, 58, 60, 62, 63, 64, 65, 68, 69, 70, 72, 73, 76, 77, 78, 81, 82, 84, 85, 86, 88, 89, 90, 91, 93, 97])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_19_ok : batch122_19.all check122 = true := by decide

private def batch122_20 : List (Nat × Nat × List Nat) := [
  (0x70a66e097a1e471c761e85be266bc7, 0x91e867a1dbffffffffff, [3, 16, 19, 21, 24, 28, 30, 33, 36, 37, 38, 43, 44, 46, 48, 49, 53, 54, 55, 56, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 74]),
  (0x69cbfa152b52d4ad5e80b1a7fff, 0x7482f7309195666559dbcc42fb47f, [6, 15, 20, 21, 23, 25, 28, 30, 47, 50, 55, 56, 58, 59, 61, 64, 66, 68, 70, 71, 72, 77, 81, 82, 90, 91, 93, 94, 97, 99]),
  (0xba09ac00e982b8e38af9a3ff29be8b, 0x3a8ffffffffffffff, [2, 5, 7, 11, 15, 21, 24, 27, 28, 31, 32, 33, 34, 35, 37, 39, 41, 46, 48, 50, 51, 60, 62]),
  (0x3de7ee55617f912dd805e55620610f, 0x6eb551d54a27fffffffff, [15, 22, 23, 28, 29, 34, 35, 36, 37, 38, 39, 41, 43, 44, 45, 47, 48, 49, 52, 53, 54, 57, 60, 64, 65, 67, 68, 76, 77, 78])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_20_ok : batch122_20.all check122 = true := by decide

private def batch122_21 : List (Nat × Nat × List Nat) := [
  (0x4e1ab41f4a9e37ffffffff, 0x68b391190b8806667fb8bd9dd8cba7, [16, 25, 32, 33, 34, 36, 38, 40, 46, 48, 49, 51, 53, 55, 59, 61, 64, 67, 68, 73, 76, 78, 79, 83]),
  (0xfd5b51ee32ce21d49503fffff, 0x106fa240c5e538867b8d6173f6e827d, [7, 17, 22, 32, 33, 35, 43, 46, 48, 51, 60, 63, 64, 70, 71, 76, 78, 79, 80, 81, 83, 84, 85, 86, 88, 90, 91, 92, 94, 95]),
  (0x14a2d54a2d54a2d552eb552eb552eb5, 0x3e0ffffffffffffff, [9, 16, 22, 24, 25, 29, 33, 34, 35, 38, 40, 41, 44, 45, 46, 47, 52, 54, 58, 59]),
  (0x385a28d3ae978fffffffff, 0x9200865b8e3ac8abb28e38967bfedb, [17, 19, 24, 26, 30, 32, 33, 36, 38, 39, 41, 42, 48, 49, 50, 51, 52, 53, 56, 57, 58, 64, 67, 69, 70, 71, 72, 80])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_21_ok : batch122_21.all check122 = true := by decide

private def batch122_22 : List (Nat × Nat × List Nat) := [
  (0x190804cc1ab6dd3e0d124a9f337fbd9, 0x3d56be0d3e0a550ffffffff, [23, 27, 28, 30, 32, 34, 35, 37, 38, 40, 43, 47, 48, 49, 52, 54, 58, 62, 64, 66, 68, 70, 72, 73, 75, 77, 80, 85, 87]),
  (0x1e6d9e2a0c970a66bc5b3eae19261f, 0x11a7e9a9a069dfffffffff, [19, 20, 23, 25, 30, 32, 33, 37, 39, 40, 41, 43, 46, 49, 50, 52, 53, 57, 58, 61, 62, 63, 64, 65, 67, 70, 74, 75, 78, 79]),
  (0x1556552d59555556555555952d56555, 0xccd333ffffffffffff, [5, 11, 13, 16, 17, 21, 24, 27, 28, 32, 33, 35, 37, 39, 45, 46, 49, 50, 53, 54, 57, 58]),
  (0x2e85311dcd7a2fffffffff, 0x6ea1cb9a942623e0ee6f5a98b1ea27, [6, 25, 26, 28, 29, 30, 32, 35, 39, 42, 43, 44, 46, 48, 49, 50, 52, 58, 59, 61, 62, 63, 64, 65, 66, 67, 69, 71, 74, 75, 76, 79, 80])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_22_ok : batch122_22.all check122 = true := by decide

private def batch122_23 : List (Nat × Nat × List Nat) := [
  (0x21892f542db9efffffffff, 0xf4740f90688f29ac3ba7d83f4743f, [5, 7, 16, 26, 27, 30, 31, 35, 42, 46, 48, 49, 50, 51, 52, 53, 54, 57, 58, 59, 60, 61, 62, 63, 66, 74, 75, 76, 77]),
  (0x1bc284d37af09fffffffff, 0x12c83f6c74a26a7e06a6eb47240fb2d, [7, 16, 18, 19, 22, 23, 30, 32, 35, 39, 40, 41, 44, 49, 50, 54, 57, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 71, 76]),
  (0x153443222324535554d76ceeecf74d5, 0xce33fffffffffffff, [1, 2, 5, 11, 16, 19, 20, 21, 23, 30, 32, 33, 34, 35, 38, 39, 41, 43, 44, 45, 46, 47, 48, 51, 52, 56, 58, 62, 64]),
  (0x11a7e9a9a069dfffffffff, 0x1e6d9e2a0c970a66bc5b3eae19261f, [19, 20, 23, 25, 30, 32, 33, 37, 39, 40, 41, 43, 46, 49, 50, 52, 53, 57, 58, 61, 62, 63, 64, 65, 67, 70, 74, 75, 78, 79])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_23_ok : batch122_23.all check122 = true := by decide

private def batch122_24 : List (Nat × Nat × List Nat) := [
  (0x89ffb1c801bbfffffffff, 0x6bec1f80416cfd0325f7f81f20a7f, [17, 19, 21, 24, 26, 29, 33, 35, 36, 38, 39, 42, 45, 55, 59, 61, 62, 63, 66, 68, 69, 73, 76]),
  (0x735ae9a294c7fffffffff, 0x1aa126ea193a2a7a86ae8d9ea26dea9, [1, 19, 23, 27, 30, 32, 35, 36, 37, 38, 40, 43, 46, 47, 49, 50, 51, 52, 53, 54, 62, 64, 69, 71, 77, 80]),
  (0x6eb551d54a27fffffffff, 0x3de7ee55617f912dd805e55620610f, [15, 22, 23, 28, 29, 34, 35, 36, 37, 38, 39, 41, 43, 44, 45, 47, 48, 49, 52, 53, 54, 57, 60, 64, 65, 67, 68, 76, 77, 78]),
  (0x539e656618d7fffffffff, 0x13a65e4b5838dd99138f94b61668df, [10, 13, 20, 24, 26, 27, 28, 30, 31, 32, 36, 37, 40, 41, 42, 43, 45, 46, 47, 50, 52, 53, 54, 56, 57, 58, 59, 62, 65, 67, 69, 72, 76, 77])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_24_ok : batch122_24.all check122 = true := by decide

private def batch122_25 : List (Nat × Nat × List Nat) := [
  (0x154b3ca222db2d55552c92eeeb0cb55, 0x3ce30fffffffffffff, [5, 7, 8, 9, 10, 11, 24, 25, 30, 31, 32, 37, 39, 42, 43, 45, 48, 49, 50, 51, 53, 54, 58, 62, 64, 66, 68]),
  (0x348af1c2bb4ffffffffff, 0x52aaa4f6147cd8d393075e436aaad7, [1, 9, 22, 23, 28, 30, 31, 32, 36, 39, 40, 41, 42, 45, 47, 48, 49, 53, 54, 57, 58, 60, 63, 64, 67, 71, 73, 77, 78]),
  (0x1864364f679ffffffffff, 0xf6a7874c21f6c1f241ef34786a43f, [11, 17, 18, 21, 23, 26, 28, 31, 33, 41, 44, 46, 47, 48, 49, 51, 53, 56, 57, 58, 60, 65, 66, 71, 73, 74]),
  (0x1553322222333555554cceeeeeccd55, 0xc02ff3ffffffffffff, [3, 5, 9, 11, 17, 18, 21, 24, 27, 28, 30, 35, 37, 39, 40, 44, 48, 49, 51, 52, 55, 59, 60, 62, 64, 68, 70])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_25_ok : batch122_25.all check122 = true := by decide

private def batch122_26 : List (Nat × Nat × List Nat) := [
  (0xa247e076ebffffffffff, 0xc38296053d6b0b54bca50d7e5af8f3, [11, 14, 16, 17, 19, 23, 32, 36, 38, 39, 40, 41, 45, 46, 49, 52, 53, 54, 55, 57, 58, 59, 64, 68, 70, 76]),
  (0x91e867a1dbffffffffff, 0x70a66e097a1e471c761e85be266bc7, [3, 16, 19, 21, 24, 28, 30, 33, 36, 37, 38, 43, 44, 46, 48, 49, 53, 54, 55, 56, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 74]),
  (0x1554caa222acd55555532aeeeab3555, 0x30c2f3cffffffffffff, [1, 5, 7, 9, 15, 17, 18, 23, 26, 27, 29, 32, 33, 36, 40, 46, 47, 49, 51, 56, 64, 70, 72]),
  (0x15552aaa2aab55555554aaaeaaad555, 0xfffe0003fffffffffff, [30, 44, 74])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_26_ok : batch122_26.all check122 = true := by decide

private def batch122_27 : List (Nat × Nat × List Nat) := [
  (0xfffe0003fffffffffff, 0x15552aaa2aab55555554aaaeaaad555, [30, 44, 74]),
  (0x30c2f3cffffffffffff, 0x1554caa222acd55555532aeeeab3555, [1, 5, 7, 9, 15, 17, 18, 23, 26, 27, 29, 32, 33, 36, 40, 46, 47, 49, 51, 56, 64, 70, 72]),
  (0x2f09bc2ffffffffffff, 0x839a3c19dc39e2aae18f119f0e98fb, [3, 5, 9, 13, 20, 22, 26, 30, 31, 33, 34, 35, 37, 39, 40, 41, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 58, 60, 62, 63, 65, 67, 69, 70]),
  (0x2d165d2ffffffffffff, 0xa79d7a23c9a1f81f81e9b0ee85186b, [67, 68, 70])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_27_ok : batch122_27.all check122 = true := by decide

private def batch122_28 : List (Nat × Nat × List Nat) := [
  (0x21da91effffffffffff, 0x881cb99f6adae9a292a4198b1fbbf, [9, 13, 14, 15, 18, 19, 21, 22, 25, 28, 30, 31, 34, 35, 39, 41, 43, 44, 45, 46, 51, 53, 54, 56, 58, 60, 61, 66]),
  (0x20fa83effffffffffff, 0x4e27037425826d26f96f44fc6e37f, [5, 7, 10, 11, 13, 18, 19, 21, 22, 23, 26, 28, 29, 31, 33, 34, 37, 38, 41, 42, 47, 48, 62, 63, 64, 65]),
  (0xf92d83ffffffffffff, 0xa0728e9e1d322da92ecd1e1a3ac7eb, [4, 9, 15, 16, 17, 19, 20, 21, 22, 24, 27, 29, 32, 34, 35, 38, 40, 41, 42, 43, 45, 46, 47, 48, 50, 51, 54, 55, 56, 58, 59, 60, 63, 66]),
  (0xccd333ffffffffffff, 0x1556552d59555556555555952d56555, [5, 11, 13, 16, 17, 21, 24, 27, 28, 32, 33, 35, 37, 39, 45, 46, 49, 50, 53, 54, 57, 58])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_28_ok : batch122_28.all check122 = true := by decide

private def batch122_29 : List (Nat × Nat × List Nat) := [
  (0xc02ff3ffffffffffff, 0x1553322222333555554cceeeeeccd55, [3, 5, 9, 11, 17, 18, 21, 24, 27, 28, 30, 35, 37, 39, 40, 44, 48, 49, 51, 52, 55, 59, 60, 62, 64, 68, 70]),
  (0x751d47ffffffffffff, 0x1a6bc38a74fc232d2cef0346b8f0a69, [3, 4, 10, 16, 17, 19, 24, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 38, 41, 42, 43, 48, 51, 52, 55, 56, 58, 59, 62, 64, 65, 66, 69]),
  (0x3ce30fffffffffffff, 0x154b3ca222db2d55552c92eeeb0cb55, [5, 7, 8, 9, 10, 11, 24, 25, 30, 31, 32, 37, 39, 42, 43, 45, 48, 49, 50, 51, 53, 54, 58, 62, 64, 66, 68]),
  (0x3354cfffffffffffff, 0x3973cf6e61950fe03d59e62430c58f, [3, 8, 9, 10, 15, 17, 18, 22, 23, 26, 27, 32, 33, 34, 35, 36, 39, 40, 43, 48, 49, 50, 52, 56, 57, 58, 59, 60, 61, 62, 64])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_29_ok : batch122_29.all check122 = true := by decide

private def batch122_30 : List (Nat × Nat × List Nat) := [
  (0x17a85fffffffffffff, 0x98ef7af9f91bef98209d818284239b, [11, 13, 19, 20, 21, 22, 27, 28, 29, 30, 31, 34, 36, 37, 38, 39, 40, 44, 48, 53, 55, 56, 57, 58, 59, 61, 62, 65, 66]),
  (0xd1d3fffffffffffff, 0x1398ca573641825656f9f64c56b398d, [2, 3, 4, 7, 9, 11, 15, 16, 19, 21, 22, 23, 25, 27, 30, 31, 33, 34, 36, 37, 38, 39, 42, 43, 46, 47, 50, 51, 52, 53, 56, 57, 59, 62, 63, 64, 66]),
  (0xce33fffffffffffff, 0x153443222324535554d76ceeecf74d5, [1, 2, 5, 11, 16, 19, 20, 21, 23, 30, 32, 33, 34, 35, 38, 39, 41, 43, 44, 45, 46, 47, 48, 51, 52, 56, 58, 62, 64]),
  (0xb54bfffffffffffff, 0x70a456fbeeddb165c9122082576bc7, [1, 3, 6, 9, 12, 13, 21, 22, 25, 26, 27, 30, 32, 33, 34, 38, 39, 43, 44, 47, 48, 49, 51, 52, 53, 54, 56, 57, 58, 61])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_30_ok : batch122_30.all check122 = true := by decide

private def batch122_31 : List (Nat × Nat × List Nat) := [
  (0x965bfffffffffffff, 0x7d91188c3eef67a864220f3b9dd907, [2, 7, 11, 13, 14, 15, 16, 20, 21, 22, 26, 30, 33, 36, 37, 40, 41, 43, 47, 49, 51, 52, 55, 57, 58, 59, 60, 61, 64]),
  (0x3e0ffffffffffffff, 0x14a2d54a2d54a2d552eb552eb552eb5, [9, 16, 22, 24, 25, 29, 33, 34, 35, 38, 40, 41, 44, 45, 46, 47, 52, 54, 58, 59]),
  (0x3a8ffffffffffffff, 0xba09ac00e982b8e38af9a3ff29be8b, [2, 5, 7, 11, 15, 21, 24, 27, 28, 31, 32, 33, 34, 35, 37, 39, 41, 46, 48, 50, 51, 60, 62]),
  (0x29affffffffffffff, 0xd26c16ef04e34cd334e37c225f26d3, [2, 3, 4, 5, 6, 9, 11, 13, 14, 15, 17, 20, 23, 25, 26, 27, 29, 32, 35, 36, 37, 40, 41, 44, 47, 48, 51, 57, 60])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch122_31_ok : batch122_31.all check122 = true := by decide

def cases122 : List (Nat × Nat × List Nat) :=
  batch122_0 ++
  batch122_1 ++
  batch122_2 ++
  batch122_3 ++
  batch122_4 ++
  batch122_5 ++
  batch122_6 ++
  batch122_7 ++
  batch122_8 ++
  batch122_9 ++
  batch122_10 ++
  batch122_11 ++
  batch122_12 ++
  batch122_13 ++
  batch122_14 ++
  batch122_15 ++
  batch122_16 ++
  batch122_17 ++
  batch122_18 ++
  batch122_19 ++
  batch122_20 ++
  batch122_21 ++
  batch122_22 ++
  batch122_23 ++
  batch122_24 ++
  batch122_25 ++
  batch122_26 ++
  batch122_27 ++
  batch122_28 ++
  batch122_29 ++
  batch122_30 ++
  batch122_31

theorem certificates122 : cases122.all (fun (s,t,ks) =>
    certified 122 (s ^^^ (s &&& t)) (s &&& t) ks) = true := by
  change cases122.all check122 = true
  simp only [cases122, List.all_append,
    batch122_0_ok, batch122_1_ok, batch122_2_ok, batch122_3_ok,
    batch122_4_ok, batch122_5_ok, batch122_6_ok, batch122_7_ok,
    batch122_8_ok, batch122_9_ok, batch122_10_ok, batch122_11_ok,
    batch122_12_ok, batch122_13_ok, batch122_14_ok, batch122_15_ok,
    batch122_16_ok, batch122_17_ok, batch122_18_ok, batch122_19_ok,
    batch122_20_ok, batch122_21_ok, batch122_22_ok, batch122_23_ok,
    batch122_24_ok, batch122_25_ok, batch122_26_ok, batch122_27_ok,
    batch122_28_ok, batch122_29_ok, batch122_30_ok, batch122_31_ok, Bool.and_self]

theorem excluded122 (s t : Nat) (ks : List Nat)
    (h : (s,t,ks) ∈ cases122) (x : Bits) :
    ¬Golay.complementary 122 (sparse (s ^^^ (s &&& t)) 0 x)
      (sparse (s &&& t) 122 x) := by
  exact rejection _ _ _ _ (List.all_eq_true.mp certificates122 _ h) x

theorem no_binary_pair122 (s t : Nat) (ks : List Nat)
    (h : (s,t,ks) ∈ cases122) (x y : Golay.Row)
    (hx : Golay.binary 122 x) (hy : Golay.binary 122 y)
    (hs : ∀ i, i<122 → s.testBit i = decide (x i=y i))
    (ht : ∀ i, i<122 → t.testBit i = decide (x i=y (121-i))) :
    ¬Golay.complementary 122 x y :=
  reject_original 122 (by decide) s t ks (List.all_eq_true.mp certificates122 _ h)
    x y hx hy hs ht

#print axioms no_binary_pair122

#print axioms excluded122
end SignParity
