import MajoritySigns

namespace ShortSigns136
open SignParity
set_option Elab.async false

private def check : Nat × Nat × List Nat → Bool := fun (s,t,ks) =>
  certified 136 (s ^^^ (s &&& t)) (s &&& t) ks

private def batch0 : List (Nat × Nat × List Nat) := [
  (0x3458e5d3fffffffffffff, 0x593474d9564d1d365593474d9564d1d365, [67, 70, 77]),
  (0xa50af0af5affffffffffff, 0x3564ba19567a2d9533564ba19567a2d953, [76, 79, 81]),
  (0x13012b2b7f37fffffffffff, 0x135008f83e0eff537135008f83e0eff537, [74, 75, 83]),
  (0x2122055fbb7bfffffffffff, 0x7312c66399cb731f07312c66399cb731f, [73, 76, 80]),
  (0x5a5ffaa005a5fffffffffff, 0x292507d95641f5b6b292507d95641f5b6b, [84, 85, 87]),
  (0x37066e96899f13ffffffffff, 0x44b37f84621fecd22bb4c807b9de0132dd, [87, 89, 90]),
  (0x6d5e3e2b838549ffffffffff, 0x5f4d7fa7c1a014d055f4d7fa7c1a014d05, [86, 89, 90]),
  (0xec1c536935c7c8ffffffffff, 0x413d90df504f6437d413d90df504f6437d, [87, 90, 91])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch0_ok : batch0.all check = true := by decide

private def batch1 : List (Nat × Nat × List Nat) := [
  (0x68b03458e5d3f2e9fffffffff, 0x59342c9a3a6cbd36559342c9a3a6cbd365, [84, 87, 94]),
  (0xc4111e75518777dcfffffffff, 0x567b8865559ee2195567b8865559ee2195, [82, 87, 93]),
  (0xc898644ccdd9e6ecfffffffff, 0x596121a9c6a7b7965596121a9c6a7b7965, [83, 86, 93]),
  (0x129078252b5be1f6b7ffffffff, 0x1b573b71639b4b16cc972d263971231527, [90, 92, 95]),
  (0x6efb877dcc411e2089ffffffff, 0x45080428aebdfef5d45080428aebdfef5d, [96, 98, 99]),
  (0xd088304417ddf3eef4ffffffff, 0x16340b1a3a72fd39716340b1a3a72fd397, [89, 90, 97]),
  (0x1144740894d6efd1dd77fffffff, 0xcc0141a9ef405884dee5fd086a7d7fccf, [91, 93, 97]),
  (0x2244992244ddbb66ddbbfffffff, 0xeed2ddc3c44b488f0eed2ddc3c44b488f, [91, 94, 98])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch1_ok : batch1.all check = true := by decide

private def batch2 : List (Nat × Nat × List Nat) := [
  (0x3458000000ffffffe5d3fffffff, 0x1152a203fbab577f01152a203fbab577f, [72, 74, 75]),
  (0x50a0000000fffffffaf5fffffff, 0x19aacc01813998869ee6637e7fccaa67f, [79, 81, 88]),
  (0x50a0000000fffffffaf5fffffff, 0x3355980335756616b2979951533fe65533, [84, 91, 93]),
  (0x68b0000000fffffff2e9fffffff, 0x1152a203fbab577f01152a203fbab577f, [73, 75, 76]),
  (0x778734b39aa632d31e11fffffff, 0x4170901a696e3459f065d38969a7f6f17d, [98, 101, 102]),
  (0x778734b39aa632d31e11fffffff, 0x4170be1268eb7cb2d4b2c128e9b782f17d, [98, 101, 102]),
  (0xd160000000fffffff974fffffff, 0x1152a203fbab577f01152a203fbab577f, [74, 76, 77]),
  (0x1a2c0000000fffffffcba7ffffff, 0x1152a203fbab577f01152a203fbab577f, [61, 62, 64])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch2_ok : batch2.all check = true := by decide

private def batch3 : List (Nat × Nat × List Nat) := [
  (0x1a2c00028ff00ebfffcba7ffffff, 0x1152a203fbab577f01152a203fbab577f, [75, 77, 78]),
  (0xb4013200b40fd2ffb37fd2ffffff, 0x3583306b329f33e533583306b329f33e53, [101, 104, 106]),
  (0xda92c57abb8e22a15cb6a4ffffff, 0x5f619e4157d8679055f619e4157d867905, [103, 106, 107]),
  (0xdaad3a854471dd5ea34aa4ffffff, 0x5f619e4157d8679055f619e4157d867905, [103, 106, 107]),
  (0x1687599a5bf33025a6651e97fffff, 0x29f0867918df128b692eb704e7619ef06b, [106, 107, 109]),
  (0x1702ff05fe00ff805f00bf17fffff, 0x21a4d0723b1f4da7b21a4d0723b1f4da7b, [100, 101, 109]),
  (0x31e108f0aa88eeaaf0ef7873fffff, 0x51d4b51d54752d47551d4b51d54752d475, [103, 107, 108]),
  (0x31e2f70f557711550f10b873fffff, 0x51d4b51d54752d47551d4b51d54752d475, [103, 107, 108])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch3_ok : batch3.all check = true := by decide

private def batch4 : List (Nat × Nat × List Nat) := [
  (0x5888b143aa72b1aa3d72eee5fffff, 0x2fa631f8ae0739a0b2fa631f8ae0739a0b, [102, 103, 111]),
  (0x729c00000000ffffffffc6b1fffff, 0x4be95a0b52fa5682d4be95a0b52fa5682d, [75, 78, 80]),
  (0x729c00001ca71ac7ffffc6b1fffff, 0x4be95a0b52fa5682d4be95a0b52fa5682d, [75, 78, 80]),
  (0xd16068b00000fffff2e9f974fffff, 0x593474d9564d1d365593474d9564d1d365, [101, 104, 111]),
  (0xd16068b03458e5d3f2e9f974fffff, 0x593474d9564d1d365593474d9564d1d365, [101, 104, 111]),
  (0xd163974fcba71a2c0d163974fffff, 0x593474d9564d1d365593474d9564d1d365, [101, 104, 111]),
  (0xd163974fffff00000d163974fffff, 0x593474d9564d1d365593474d9564d1d365, [101, 104, 111]),
  (0x2d16863d0bf6f0902f439e974bffff, 0x29e84fa2945f21794d617b05d6ba0de86b, [111, 112, 114])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch4_ok : batch4.all check = true := by decide

private def batch5 : List (Nat × Nat × List Nat) := [
  (0x30fcccccccccccccccccccc0f3ffff, 0x57dc11df30477c41557dc11df30477c415, [9, 105, 114]),
  (0x5b21684da0000ffffa4de97b25ffff, 0x291f3e2535b83076b291f3e2535b83076b, [112, 113, 115]),
  (0x891040c082244ddbbefcfdf76effff, 0xeed2ddc3c44b488f0eed2ddc3c44b488f, [105, 108, 112]),
  (0x8912648910000ffff76ed9b76effff, 0xeed2ddc3c44b488f0eed2ddc3c44b488f, [105, 108, 112]),
  (0xb448a7e6b827aa1be2981aedd2ffff, 0x1acf51123b7750ca71acf51123b7750ca7, [108, 110, 113]),
  (0xb4a604102d090f6f4bf7df9ad2ffff, 0x29df7700a900113eb28377ff6aff11046b, [113, 114, 116]),
  (0xb50f8e45e8cb8e2ce85d8e0f52ffff, 0x29b67648ba1ab4a1697ad2a7a2ed91926b, [113, 114, 116]),
  (0xb6a2589b5d9671964526e5ba92ffff, 0x3596689a3f4b9bf7b210262d03a6e99653, [109, 112, 114])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch5_ok : batch5.all check = true := by decide

private def batch6 : List (Nat × Nat × List Nat) := [
  (0xddf731044ffff0000ddf731044ffff, 0x456f7f00cff01095d456f7f00cff01095d, [113, 115, 116]),
  (0x30fc3000000000fffffffff3c0f3fff, 0x569959a555a656695569959a555a656695, [58, 116]),
  (0x3290a4e784e3b55238de18daf6b3fff, 0x2c48912ab76edcbf02c48912ab76edcbf, [100, 103, 110]),
  (0x3683ef53d14fd0f40d7435083e93fff, 0x5f19150d9b0a898faa0e6eaf264f576705, [113, 116, 117]),
  (0x3c3330ccc3c000fffc3cccf333c3fff, 0x4451155515054775cc511d5f57555775dd, [91, 95, 101]),
  (0x3c3330ccc3c000fffc3cccf333c3fff, 0x4451155516358b46cc9d2e5397555775dd, [91, 95, 101]),
  (0x3c3330ccc3c000fffc3cccf333c3fff, 0x775dd555d5f57445335dd1505455544511, [93, 97, 103]),
  (0x3c3330ccc3c000fffc3cccf333c3fff, 0x775dd555d6c5b8763391e25c9455544511, [93, 97, 103])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch6_ok : batch6.all check = true := by decide

private def batch7 : List (Nat × Nat × List Nat) := [
  (0x5b01650dd51acd4ca7544f597f25fff, 0x357301cd5460f7980fe610f9d54c7f3153, [107, 109, 110]),
  (0x6c40956fdc9fff0006c40956fdc9fff, 0x17b8aab0fdba2a044ddfaba240f2aae217, [106, 109, 113]),
  (0x6ca83b17ab1dad4a472a1723eac9fff, 0x5f1a0df246755127cc1b75519db04fa705, [114, 117, 118]),
  (0x82c8520100e6d17498ff7fb5ecbefff, 0x383f7ac3d96b451f075d29643ca103e3f, [102, 105, 110]),
  (0x8321a34f0fcff5500c0f0d3a7b3efff, 0x1c51295c56b75c7f01c51295c56b75c7f, [103, 106, 111]),
  (0xb4045c5dfd2fff000b4045c5dfd2fff, 0x29f3d987e63fb7878e1e1203981e64306b, [117, 118, 120]),
  (0xff0f000f0ff000fff00f0fff0f00fff, 0x5555555553533553553553353555555555, [61, 122]),
  (0x1451411f2ca203aa3fbacb077d75d7ff, 0x300ffc0333fc00ff3300ffc0333fc00ff3, [111, 115, 117])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch7_ok : batch7.all check = true := by decide

private def batch8 : List (Nat × Nat × List Nat) := [
  (0x16460d1590bc73cc31c2f6574f9d97ff, 0x37ededfb32048481337ededfb320484813, [105, 108, 116]),
  (0x28a2822f1c5103553f75c70bbebaebff, 0x300ffc0333fc00ff3300ffc0333fc00ff3, [113, 117, 119]),
  (0x2d24e9c68db4bff002d24e9c68db4bff, 0x291f3e2535b83076b291f3e2535b83076b, [119, 120, 122]),
  (0x2d3413337d34bff002d3413337d34bff, 0x290dec250a437b094d6f213daf5bc84f6b, [119, 120, 122]),
  (0x2d7fc8aec014bff002d7fc8aec014bff, 0x291f3e2535b83076b291f3e2535b83076b, [119, 120, 122]),
  (0x31df53089975708ef15166ef350473ff, 0x51d3d44e38dd4347551d3d44e38dd43475, [115, 119, 120]),
  (0x3f0c330cc30fc00ffc0f3ccf33cf03ff, 0x4511455551445155555575dd75555d775d, [95, 101, 111]),
  (0x3f0c330cc30fc00ffc0f3ccf33cf03ff, 0x4511455551749d65555946d175555d775d, [95, 101, 111])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch8_ok : batch8.all check = true := by decide

private def batch9 : List (Nat × Nat × List Nat) := [
  (0x3f0c330cc30fc00ffc0f3ccf33cf03ff, 0x75dd75555d4791655559761d4555514451, [97, 103, 113]),
  (0x3f0c330cc30fc00ffc0f3ccf33cf03ff, 0x75dd75555d775d55555545114555514451, [97, 103, 113]),
  (0x41cc86a9ecc7dff0041cc86a9ecc7dff, 0x108f720f04ef1080fef708df0fb10ef7f, [110, 111, 115]),
  (0x429fd3b2ec2309d46f3bc8b23406bdff, 0x602d0183e7f4bf9f0602d0183e7f4bf9f, [112, 114, 117]),
  (0x4ba0c555cfa2dff004ba0c555cfa2dff, 0x181f70085eff107e7181f70085eff107e7, [110, 111, 114]),
  (0x4e14583e5d78dff004e14583e5d78dff, 0xeb40b5c3c52fd28f0eb40b5c3c52fd28f, [113, 116, 118]),
  (0x4e14583e5d7aaaaaaaa14583e5d78dff, 0xeb40b5c3c52fd28f0eb40b5c3c52fd28f, [113, 116, 118]),
  (0x4e145ad702d133173374bf14a5d78dff, 0xeb40b5c3c52fd28f0eb40b5c3c52fd28f, [113, 116, 118])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch9_ok : batch9.all check = true := by decide

private def batch10 : List (Nat × Nat × List Nat) := [
  (0x4e145ad702d3464d9d34bf14a5d78dff, 0xeb40b5c3c52fd28f0eb40b5c3c52fd28f, [113, 116, 118]),
  (0x4eaaaaaaaaaaaaaaaaaaaaaaaaaa8dff, 0xeb40b5c3c52fd28f0eb40b5c3c52fd28f, [53, 67, 120]),
  (0x5415144157f84f170de0157dd757d5ff, 0xc0f3c0c3cfc30fcf0c0f3c0c3cfc30fcf, [99, 105, 115]),
  (0x545444011151500ff575777fddd5d5ff, 0x3030c0ffc00fcf3f33030c0ffc00fcf3f3, [103, 109, 117]),
  (0x5d115a88ad4522e8bb5d4aeea57745ff, 0x152d52d5c54b54b57152d52d5c54b54b57, [99, 101, 118]),
  (0x5d115a88ba00000fffffa2eea57745ff, 0x152d52d5c54b54b57152d52d5c54b54b57, [99, 101, 118]),
  (0x5d115ab745fffff000005d12a57745ff, 0x152d52d5c54b54b57152d52d5c54b54b57, [99, 101, 118]),
  (0x5d115ab752badd1744a2b512a57745ff, 0x152d52d5c54b54b57152d52d5c54b54b57, [99, 101, 118])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch10_ok : batch10.all check = true := by decide

private def batch11 : List (Nat × Nat × List Nat) := [
  (0x7326efa089b31ff007326efa089b31ff, 0x2799c1c59a38399e4d8663e3a65c7c661b, [113, 114, 118]),
  (0x94d4f78b4ca4e57158dacd2e10d4d6ff, 0x1b5ca5c6663a53ad8e4a35a3999c5ac527, [117, 119, 122]),
  (0xa82a2882abf48f2b0ed02abeebabeaff, 0xc0f3c0c3cfc30fcf0c0f3c0c3cfc30fcf, [101, 107, 117]),
  (0xa8a8880222a2a00ffababbbfeeeaeaff, 0x3030c0ffc00fcf3f33030c0ffc00fcf3f3, [105, 111, 119]),
  (0xb2d3403fd34b2ff00b2d3403fd34b2ff, 0x346c8a28e74658636939e59d18ebaec9d3, [105, 108, 116]),
  (0xb63cfa95f3c6d00ff49c3056a0c392ff, 0x297ddb5fcd23ba2c71cba23b4c0524416b, [121, 122, 124]),
  (0xb82f3585e86e0c71cf89e85e530be2ff, 0x1618b4303f3d2e7971618b4303f3d2e797, [116, 117, 123]),
  (0xebffeb807ffd700ff14001fe280028ff, 0x1152a203fbab577f01152a203fbab577f, [94, 98, 100])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch11_ok : batch11.all check = true := by decide

private def batch12 : List (Nat × Nat × List Nat) := [
  (0xebffeb807ffffff0000001fe280028ff, 0x1152a203fbab577f01152a203fbab577f, [94, 98, 100]),
  (0xebfffcba7ffffff0000001a2c00028ff, 0x1152a203fbab577f01152a203fbab577f, [58, 59, 61]),
  (0xfc3f3ccc303c0ff00fc3f3ccc303c0ff, 0x4051404010145010f7f5d7f7fdfd75fdf, [99, 105, 115]),
  (0xfc3f3ccc303c0ff00fc3f3ccc303c0ff, 0x80a280802028a020fbfaebfbfefebafef, [101, 107, 117]),
  (0xfc3f3ccc303c0ff00fc3f3ccc303c0ff, 0x515041515454105455d5f7d5d5757df575, [99, 105, 115]),
  (0xfc3f3ccc303c0ff00fc3f3ccc303c0ff, 0x5d5f7d5d5757df57551504151545410545, [101, 107, 117]),
  (0xfcfcf30cf3f3f00ff03030cf30c0c0ff, 0x4041010323fc9f733106c03b3f7f7dfdf, [101, 107, 115]),
  (0xfcfcf30cf3f3f00ff03030cf30c0c0ff, 0x4041010f2fccafb0f20acc0b0f7f7dfdf, [101, 107, 115])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch12_ok : batch12.all check = true := by decide

private def batch13 : List (Nat × Nat × List Nat) := [
  (0xfcfcf30cf3f3f00ff03030cf30c0c0ff, 0x8082020313fc6fb33209c0373fbfbefef, [102, 108, 116]),
  (0xfcfcf30cf3f3f00ff03030cf30c0c0ff, 0x8082020f1fcc5f70f105cc070fbfbefef, [102, 108, 116]),
  (0xfcfcf30cf3f3f00ff03030cf30c0c0ff, 0x51514545141451594d6575d7d75d5d7575, [101, 107, 115]),
  (0xfcfcf30cf3f3f00ff03030cf30c0c0ff, 0x51514545d4d752557155b514d45d5d7575, [101, 107, 115]),
  (0xfcfcf30cf3f3f00ff03030cf30c0c0ff, 0x5d5d757517145e554d5585d71751514545, [103, 109, 117]),
  (0xfcfcf30cf3f3f00ff03030cf30c0c0ff, 0x5d5d7575d7d75d59716545141451514545, [103, 109, 117]),
  (0x11c3b88ad81acdef084ca7e4aee23c77f, 0x46d6e934c4215a255ba57bdcd368949df, [116, 117, 122]),
  (0x144501555555555555555555557f5dd7f, 0x30cffcc333cc00cf330cffcc333cc00cf3, [111, 115, 121])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch13_ok : batch13.all check = true := by decide

private def batch14 : List (Nat × Nat × List Nat) := [
  (0x1445015556a5996aa9665a95557f5dd7f, 0x30cffcc333cc00cf330cffcc333cc00cf3, [111, 115, 121]),
  (0x1445015557f5dd7f01445015557f5dd7f, 0x30cffcc333cc00cf330cffcc333cc00cf3, [111, 115, 121]),
  (0x16619a03fa67997f016619a03fa67997f, 0x2c76b7a5360f28cbb22ceb0f935a1291cb, [115, 116, 121]),
  (0x1952a603f9ab567f01952a603f9ab567f, 0x52808c40528000000ffffffeb5fdcefeb5, [114, 116, 119]),
  (0x1952a603f9ab567f01952a603f9ab567f, 0x52808c45dbaf72140fd7b10a245dcefeb5, [114, 116, 119]),
  (0x1952a603f9ab567f01952a603f9ab567f, 0x52808c517b8c6200aaffb9ce2175cefeb5, [114, 116, 119]),
  (0x1952a603f9ab567f01952a603f9ab567f, 0x52808c54f2a31014aad7f73ab0d5cefeb5, [114, 116, 119]),
  (0x1952a603f9ab567f01952a603f9ab567f, 0x528098e0d1fdf2140fd7b04074f8e6feb5, [114, 116, 119])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch14_ok : batch14.all check = true := by decide

private def batch15 : List (Nat × Nat × List Nat) := [
  (0x1952a603f9ab567f01952a603f9ab567f, 0x528098e558d280000ffffeb4e558e6feb5, [114, 116, 119]),
  (0x1952a603f9ab567f01952a603f9ab567f, 0x528098f1f8f19014aad7f670e070e6feb5, [114, 116, 119]),
  (0x1952a603f9ab567f01952a603f9ab567f, 0x528098f471dee200aaffb88471d0e6feb5, [114, 116, 119]),
  (0x1a162f3af8d88e5cc58ee4e0a30b97a7f, 0x58d4275a3c408d548ed54efdc3a51bd4e5, [109, 114, 116]),
  (0x1a893bc273f5e4496dd85031bc236ea7f, 0x48abbea9f04cbabc0fc2a2cdf06a822aed, [117, 119, 123]),
  (0x1b0c3603f93cf27f01b0c3603f93cf27f, 0x5e81425666a42817aa17ebda9995bd7e85, [120, 123, 124]),
  (0x1b1d291a76b4727f01b1d291a76b4727f, 0x5ec43afba20a3dc855ec43afba20a3dc85, [120, 123, 124]),
  (0x1b85ced73db6d8c69ce49243148c5e27f, 0x44b89d29694b91d22bb4762d696b46e2dd, [122, 124, 125])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch15_ok : batch15.all check = true := by decide

private def batch16 : List (Nat × Nat × List Nat) := [
  (0x1d486a780366aa1e87aa993fe1a9ed47f, 0x4ca572dffed432bf8e02b3d48004b15acd, [114, 118, 123]),
  (0x1fb556d191940f817e0fd67674955207f, 0x244d900462009b224dbb26ffb9dff64ddb, [100, 103, 117]),
  (0x238793583cf5703e83f150c3e5361e3bf, 0x8f15c3bc23c570ef08f15c3bc23c570ef, [117, 118, 124]),
  (0x2387935bc30a8fc17c0eaf3c25361e3bf, 0x8f15c3bc23c570ef08f15c3bc23c570ef, [117, 118, 124]),
  (0x238f6b355a20d7e71814fba553290e3bf, 0x8f15c3bc23c570ef08f15c3bc23c570ef, [117, 118, 124]),
  (0x238f6b36a5df2818e7eb045a93290e3bf, 0x8f15c3bc23c570ef08f15c3bc23c570ef, [117, 118, 124]),
  (0x2752b903f62b51bf02752b903f62b51bf, 0x157ea8f7c10ea8157157ea8f7c10ea8157, [120, 121, 123]),
  (0x2d0047c03e200b40fd2ffb83fc1dff4bf, 0x3583306b329f33e533583306b329f33e53, [119, 122, 124])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch16_ok : batch16.all check = true := by decide

private def batch17 : List (Nat × Nat × List Nat) := [
  (0x2d004c802d000000ffffff4bfecdff4bf, 0x3583306b329f33e533583306b329f33e53, [119, 122, 124]),
  (0x2fc8e12ab78ec0bf02fc8e12ab78ec0bf, 0x83bae3c565dcb31aa732c4595c38a23ef, [116, 117, 121]),
  (0x30ffc303f3c00f3f030ffc303f3c00f3f, 0x554504441455555555555555d7dddf5d55, [33, 95, 128]),
  (0x33c3c030c03c3cc0fcc3c3fcf3fc3c33f, 0x4544155555555555555555555557dd5df, [5, 114, 119]),
  (0x34896b2961e4054ccd5fd8796b296ed3f, 0x593419d6c9467d365593419d6c9467d365, [115, 118, 125]),
  (0x3760231c73bf913f03760231c73bf913f, 0x45fe4effffee4ff455d00d8800008d805d, [111, 113, 126]),
  (0x37e737ee2fd9dceaa8c4640b88131813f, 0x45f16473e230e438e8e3d8f3b831d9705d, [123, 125, 126]),
  (0x3b01a2400077dd50f54411fffdba7f23f, 0x41318b69c692e737d41318b69c692e737d, [121, 124, 125])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch17_ok : batch17.all check = true := by decide

private def batch18 : List (Nat × Nat × List Nat) := [
  (0x3b0714d9b28e0dc0fc4f8eb264d71f23f, 0x413d90df504f6437d413d90df504f6437d, [121, 124, 125]),
  (0x3b0714d9bc4fc8f690ec0dc264d71f23f, 0x413d90df504f6437d413d90df504f6437d, [121, 124, 125]),
  (0x3b0714da43b037096f13f23da4d71f23f, 0x413d90df504f6437d413d90df504f6437d, [121, 124, 125]),
  (0x3b0714da4d71f23f03b0714da4d71f23f, 0x413d90df504f6437d413d90df504f6437d, [121, 124, 125]),
  (0x3b3db92ab624323f03b3db92ab624323f, 0x417c38bd0bd1c3e82be83c742f42e3c17d, [121, 124, 125]),
  (0x3bc30edd88788631739ee1ee448f3c23f, 0x69cb08d6594ef2c6969cb08d6594ef2c69, [113, 116, 121]),
  (0x3cc0cf03f0cfcc3f03cc0cf03f0cfcc3f, 0x75ff5d5555555555555555555555450051, [11, 115, 126]),
  (0x3f1b0278d0838dd0f44e3ef4e1bf2703f, 0x104a482555bedadf7104a482555bedadf7, [110, 112, 115])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch18_ok : batch18.all check = true := by decide

private def batch19 : List (Nat × Nat × List Nat) := [
  (0x3f3cf3003cfccc033fccc0c3ff30c303f, 0xc3c303f303f3c3cf0c3c303f303f3c3cf, [103, 111, 117]),
  (0x53180d8dee9650496df596884e4fe735f, 0x311ea7a535a1a8773311ea7a535a1a8773, [115, 119, 124]),
  (0x5ad0f96317a41c5b25c7da173960f4a5f, 0x29a191e99c18ab064d9f2ae7c668767a6b, [124, 125, 127]),
  (0x5c2b8846698d67e8e8194e699dee2bc5f, 0x21c210e1378f7bc7b21c210e1378f7bc7b, [120, 121, 126]),
  (0x5c2c77ba698c981717e6ce69a211cbc5f, 0x21c210e1378f7bc7b21c210e1378f7bc7b, [120, 121, 126]),
  (0x654c1223bb7cd59f0654c1223bb7cd59f, 0x5affc5dd0bba3ff5aa5003a22f445c00a5, [117, 119, 124]),
  (0x6b1c421684238d60f94e3bde97bdc729f, 0x5a009c106bdc93eee88836c429f7c6ffa5, [121, 123, 124]),
  (0x6bd3fcca42a71b6b29271abdacc03429f, 0x5a047cded549d378b2e1346d5484c1dfa5, [121, 123, 124])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch19_ok : batch19.all check = true := by decide

private def batch20 : List (Nat × Nat × List Nat) := [
  (0x6c02b54078842a48edabdee1fd52bfc9f, 0x42f2e72ee819bb5fcc052267e88b18b0bd, [115, 117, 127]),
  (0x6c789436c291e360f93876bc93d6e1c9f, 0x42cbe41a344ae19fcc0678add3a7d82cbd, [124, 126, 127]),
  (0x6d944d0cefb877dcc411e208cf4dd649f, 0x43e15e0f50f85783d43e15e0f50f85783d, [124, 126, 127]),
  (0x6d944d0cf4dd649f06d944d0cf4dd649f, 0x43e15e0f50f85783d43e15e0f50f85783d, [124, 126, 127]),
  (0x6d944d0f0b229b60f926bb2f0f4dd649f, 0x43e15e0f50f85783d43e15e0f50f85783d, [124, 126, 127]),
  (0x6d944d0f104788233bee1df70f4dd649f, 0x43e15e0f50f85783d43e15e0f50f85783d, [124, 126, 127]),
  (0x6d9720106ff6ecbcc2c89009f7fb1649f, 0x43e15e0f50f85783d43e15e0f50f85783d, [124, 126, 127]),
  (0x6d9720107493ffff000036d1f7fb1649f, 0x43e15e0f50f85783d43e15e0f50f85783d, [124, 126, 127])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch20_ok : batch20.all check = true := by decide

private def batch21 : List (Nat × Nat × List Nat) := [
  (0x6d9720138b6c0000ffffc92e37fb1649f, 0x43e15e0f50f85783d43e15e0f50f85783d, [124, 126, 127]),
  (0x6d972013900913433d376ff637fb1649f, 0x43e15e0f50f85783d43e15e0f50f85783d, [124, 126, 127]),
  (0x7203cac5cac3fb1f07203cac5cac3fb1f, 0x21bc0f613790fc27b21bc0f613790fc27b, [110, 113, 124]),
  (0x7203cac5cafaf4baa2d0a0ac5cac3fb1f, 0x21bc0f613790fc27b21bc0f613790fc27b, [110, 113, 124]),
  (0x72529383e36b5b1f072529383e36b5b1f, 0x4a402184021840252b5bfde7bfde7bfdad, [116, 119, 124]),
  (0x72529383e36b5b1f072529383e36b5b1f, 0x4a402184025200000fffffb5bfde7bfdad, [116, 119, 124]),
  (0x72529383e36b5b1f072529383e36b5b1f, 0x4a402520000000000ffffffffffb5bfdad, [116, 119, 124]),
  (0x72529383e36b5b1f072529383e36b5b1f, 0x4a402520004a40252b5bfdadfffb5bfdad, [116, 119, 124])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch21_ok : batch21.all check = true := by decide

private def batch22 : List (Nat × Nat × List Nat) := [
  (0x7395e6cab3755e6719855132ac985631f, 0x212137125b7137b7b212137125b7137b7b, [117, 120, 125]),
  (0x7af9f5d9530b8b255b2e2f35645060a1f, 0x426e9a879e1597642bd91657861ea689bd, [120, 122, 123]),
  (0x7c80cb2470e7bd11774218f1db2cfec1f, 0x10b4c7b23b21cd2f710b4c7b23b21cd2f7, [115, 116, 118]),
  (0x9dc5064bc331490d4f6d733c2d9f5c46f, 0x15fdf66cbfc34e62aab98d3c02c9904057, [117, 118, 123]),
  (0xa4e9b3972c2f0438e3df0bcb163268daf, 0x32952eb73128b56b332952eb73128b56b3, [111, 116, 123]),
  (0xa7d2f943d60b41af0a7d2f943d60b41af, 0x3767fffd4d3ecffa96a00c834d40001913, [62, 124]),
  (0xac70393616188cbcc2cee7979363f1caf, 0x377c599a6599a3eecc883a6659a665c113, [109, 115, 116]),
  (0xbd37d276a91c3d78e143c76a91b41342f, 0x3608362f95a8cd2c17cb4cea560b93ef93, [121, 122, 124])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch22_ok : batch22.all check = true := by decide

private def batch23 : List (Nat × Nat × List Nat) := [
  (0xbdab7b639212a42f0bdab7b639212a42f, 0x11d633fec8033947711d633fec80339477, [119, 121, 124]),
  (0xc0f3c0c3cfc30fcf0c0f3c0c3cfc30fcf, 0x550140411402ad1a4da74abfd77dfd7f55, [99, 105, 115]),
  (0xc0f3c0c3cfc30fcf0c0f3c0c3cfc30fcf, 0x55fd7f7dd7fea1da71a47a801441014055, [101, 107, 117]),
  (0xc1beaab0d557d830f3e41554f2aa827cf, 0x541cc4bdc42dcc7d5541cc4bdc42dcc7d5, [115, 121, 122]),
  (0xc3c303f303f3c3cf0c3c303f303f3c3cf, 0x56a69a65569a9995695666a69559a69a95, [103, 111, 117]),
  (0xd72d9e639864b14f0d72d9e639864b14f, 0x11e237834fee0502f0bf5f880d3e13b877, [119, 120, 124]),
  (0xe769e285d25ce92e8b68c5b45eb86918f, 0x23626e4ec8d89b93b23626e4ec8d89b93b, [118, 121, 126]),
  (0xe769e285eb86918f0e769e285eb86918f, 0x23626e4ec8d89b93b23626e4ec8d89b93b, [118, 121, 126])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch23_ok : batch23.all check = true := by decide

private def batch24 : List (Nat × Nat × List Nat) := [
  (0xe769e28614796e70f18961d79eb86918f, 0x23626e4ec8d89b93b23626e4ec8d89b93b, [118, 121, 126]),
  (0xe769e2862da316d174973a4b9eb86918f, 0x23626e4ec8d89b93b23626e4ec8d89b93b, [118, 121, 126]),
  (0xe769fcb4c7800000fffffe1cd2c06918f, 0x23626e4ec8d89b93b23626e4ec8d89b93b, [118, 121, 126]),
  (0xe769fcb4fe5a78a17ae1a580d2c06918f, 0x23626e4ec8d89b93b23626e4ec8d89b93b, [118, 121, 126]),
  (0xe769fcb701a5875e851e5a7f12c06918f, 0x23626e4ec8d89b93b23626e4ec8d89b93b, [118, 121, 126]),
  (0xe769fcb7387fffff000001e312c06918f, 0x23626e4ec8d89b93b23626e4ec8d89b93b, [118, 121, 126]),
  (0xe76a3588f03e132e8b3783f0ee53a918f, 0x236211b137277b93b236211b137277b93b, [118, 121, 126]),
  (0xe76a3588f142e92e8b68bd70ee53a918f, 0x236211b137277b93b236211b137277b93b, [118, 121, 126])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch24_ok : batch24.all check = true := by decide

private def batch25 : List (Nat × Nat × List Nat) := [
  (0xe76a3588fe5a8aee88aea580ee53a918f, 0x236211b137277b93b236211b137277b93b, [118, 121, 126]),
  (0xe76a3588ff2670ee88f19b00ee53a918f, 0x236211b137277b93b236211b137277b93b, [118, 121, 126]),
  (0xe76a358ae53a918f0e76a358ae53a918f, 0x236211b108d8846c4dc9dee4ef7277b93b, [118, 121, 126]),
  (0xe76a463c36c2f24f0db0bc93c39da918f, 0x236211b137277b93b236211b137277b93b, [118, 121, 126]),
  (0xe76a463c37be084f0def8213c39da918f, 0x236211b137277b93b236211b137277b93b, [118, 121, 126]),
  (0xe76a463c38a66b8f0e299ae3c39da918f, 0x236211b137277b93b236211b137277b93b, [118, 121, 126]),
  (0xe76a463c39da918f0e76a463c39da918f, 0x236211b1000000000fffffffff7277b93b, [118, 121, 126]),
  (0xe76a463c39da918f0e76a463c39da918f, 0x236211b108d8846c4dc9dee4ef7277b93b, [118, 121, 126])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch25_ok : batch25.all check = true := by decide

private def batch26 : List (Nat × Nat × List Nat) := [
  (0xe76a463c39da918f0e76a463c39da918f, 0x236211b137277b93b236211b137277b93b, [118, 121, 126]),
  (0xe76a463c39da918f0e76a463c39da918f, 0x236211b13ffffffff0000000037277b93b, [118, 121, 126]),
  (0xe76db9c036c30db0f24f3c93fc624918f, 0x236211b137277b93b236211b137277b93b, [118, 121, 126]),
  (0xe76db9c037bff7b0f2100213fc624918f, 0x236211b137277b93b236211b137277b93b, [118, 121, 126]),
  (0xe76db9c038a79470f1d61ae3fc624918f, 0x236211b137277b93b236211b137277b93b, [118, 121, 126]),
  (0xe76db9c039db6e70f1892463fc624918f, 0x236211b137277b93b236211b137277b93b, [118, 121, 126]),
  (0xe76db9c3c624918f0e76db9c3c624918f, 0x236211b108d8846c4dc9dee4ef7277b93b, [118, 121, 126]),
  (0xeea15dc000000000fffffffffc457a88f, 0x448f83b75123e0edd448f83b75123e0edd, [120, 123, 127])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch26_ok : batch26.all check = true := by decide

private def batch27 : List (Nat × Nat × List Nat) := [
  (0xeea15dc03ba85770f115ea23fc457a88f, 0x448ef555555508edd448ef555555508edd, [120, 123, 127]),
  (0xeea15dc03ba85770f115ea23fc457a88f, 0x448f83b75123e0edd448f83b75123e0edd, [120, 123, 127]),
  (0xeea15dc3c457a88f0eea15dc3c457a88f, 0x448f83b75123e0edd448f83b75123e0edd, [120, 123, 127]),
  (0xeea15dc3ffffffff000000003c457a88f, 0x448f83b75123e0edd448f83b75123e0edd, [120, 123, 127]),
  (0xeea6a23c3ba9a88f0eea6a23c3ba9a88f, 0x448bf95e868b03458e5d3f2e9e85602edd, [120, 123, 127]),
  (0xeea6a23c3ba9a88f0eea6a23c3ba9a88f, 0x448bf95e97a9fd122bb7406a1685602edd, [120, 123, 127]),
  (0xeea6a23c3ba9a88f0eea6a23c3ba9a88f, 0x448bf95ea85602edd448bf95ea85602edd, [120, 123, 127]),
  (0xeea6a23c3ba9a88f0eea6a23c3ba9a88f, 0x448bf95eb974fcba71a2c0d16285602edd, [120, 123, 127])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch27_ok : batch27.all check = true := by decide

private def batch28 : List (Nat × Nat × List Nat) := [
  (0xeed2ddc3c44b488f0eed2ddc3c44b488f, 0x22441030208910000ffff76efbf3f7ddbb, [119, 122, 126]),
  (0xeed2ddc3c44b488f0eed2ddc3c44b488f, 0x2244103204c082244ddbbefcdfb3f7ddbb, [119, 122, 126]),
  (0xeed2ddc3c44b488f0eed2ddc3c44b488f, 0x2244479d70e8cddbb2244ce8f1461dddbb, [119, 122, 126]),
  (0xeed2ddc3c44b488f0eed2ddc3c44b488f, 0x2244479f54a15ffff000057ad5061dddbb, [119, 122, 126]),
  (0xeed2ddc3c44b488f0eed2ddc3c44b488f, 0x22449920604992244ddbb66df9fb66ddbb, [119, 122, 126]),
  (0xeed2ddc3c44b488f0eed2ddc3c44b488f, 0x22449922440000000fffffffddbb66ddbb, [119, 122, 126]),
  (0xeed2ddc3c44b488f0eed2ddc3c44b488f, 0x2244ce8d30284ffff0000debf34e8cddbb, [119, 122, 126]),
  (0xeed2ddc3c44b488f0eed2ddc3c44b488f, 0x2244ce8f1461dddbb2244479d70e8cddbb, [119, 122, 126])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch28_ok : batch28.all check = true := by decide

private def batch29 : List (Nat × Nat × List Nat) := [
  (0xf00f0fffff0f00f0f0ff0f00000f0ff0f, 0x1115515155111555555557775575755777, [89, 97, 109]),
  (0xf00f0fffff0f00f0f0ff0f00000f0ff0f, 0x222aa2a2aa222aaaaaaaabbbaababaabbb, [91, 99, 111]),
  (0xf00f0fffff0f00f0f0ff0f00000f0ff0f, 0x444554545544455555555ddd55d5d55ddd, [85, 93, 105]),
  (0xf00f0fffff0f00f0f0ff0f00000f0ff0f, 0x7775575755777555555551115515155111, [87, 95, 107]),
  (0xf00ffff0ffff00f0f0ff0000f0000ff0f, 0x5555555511515515335755757755555555, [65, 130]),
  (0xf00ffff0ffff00f0f0ff0000f0000ff0f, 0x5555555522525525cc5b55b5bb55555555, [63, 67, 130]),
  (0xf00ffff0ffff00f0f0ff0000f0000ff0f, 0x5555555544545545cc5d55d5dd55555555, [61, 65, 126]),
  (0xf00ffff0ffff00f0f0ff0000f0000ff0f, 0x5555555577575575335155151155555555, [63, 126])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch29_ok : batch29.all check = true := by decide

private def batch30 : List (Nat × Nat × List Nat) := [
  (0xf00ffff0ffff00f0f0ff0000f0000ff0f, 0x55555555ee5e55e5335855858855555555, [65, 130]),
  (0xf00ffff0ffff00f0f0ff0000f0000ff0f, 0x555aa5a511a1aa153357aa7a775a5aa555, [65, 130]),
  (0xf00ffff0ffff00f0f0ff0000f0000ff0f, 0x555aa5a5eeaeaae53358aa8a885a5aa555, [65, 130]),
  (0xf030030303fc3f333303c03f3f3ff3f0f, 0x333c3fcfc0c03c333333c3fcfc0c03c333, [95, 105, 117]),
  (0xf0f3330cf3330f0f0f0f3330cf3330f0f, 0x6655995a655595aaaaaa565559a5665599, [1, 126, 127]),
  (0xf33c00f0f003ccf0f0cc3ff0f0ffc330f, 0x5551045555458f3555530e5d5555df7555, [101, 107, 111]),
  (0xf33c00f0f003ccf0f0cc3ff0f0ffc330f, 0x555df7555575b0c5555cf2515555104555, [103, 109, 113]),
  (0xf33c3f30f0cf0f00ff0f0cf0f303c330f, 0x6699595555565669966995955555656699, [113, 119, 123])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch30_ok : batch30.all check = true := by decide

private def batch31 : List (Nat × Nat × List Nat) := [
  (0x1661219a3a67b79971661219a3a67b7997, 0x2e9ffffffffffffff0000000000000068b, [57, 65, 122]),
  (0x17a446c46236225e8e85bb93b9dc9dda17, 0x27f807f93601fe01b27f807f93601fe01b, [124, 125, 128]),
  (0x17a8c57a3a15cea1717a8c57a3a15cea17, 0x27e3c8425bdec381b27e3c8425bdec381b, [124, 125, 128]),
  (0x17a8c57a3a15cea1717a8c57a3a15cea17, 0x27e3fc3b523c0381b27e3fc3b523c0381b, [124, 125, 128]),
  (0x1ac7ffffc00000000ffffffffc00001ca7, 0x4be95a0b52fa5682d4be95a0b52fa5682d, [124, 126, 129]),
  (0x1ac7ffffc00001ca71ac7ffffc00001ca7, 0x4be95a0b52fa5682d4be95a0b52fa5682d, [124, 126, 129]),
  (0x1ac7ffffc6b1fe358e5380729c00001ca7, 0x4be95a0b52fa5682d4be95a0b52fa5682d, [124, 126, 129]),
  (0x1ac7ffffc6b1fffff00000729c00001ca7, 0x4be95a0b52fa5682d4be95a0b52fa5682d, [124, 126, 129])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch31_ok : batch31.all check = true := by decide

private def batch32 : List (Nat × Nat × List Nat) := [
  (0x1ac7fffff94e00000fffff8d6000001ca7, 0x4be95a0b52fa5682d4be95a0b52fa5682d, [124, 126, 129]),
  (0x1ac7fffff94e01ca71ac7f8d6000001ca7, 0x4be95a0b52fa5682d4be95a0b52fa5682d, [124, 126, 129]),
  (0x1ac7fffffffffffff00000000000001ca7, 0x4be95a0b52fa5682d4be95a0b52fa5682d, [124, 126, 129]),
  (0x1adfde209047bfb58e52021df6fb8404a7, 0x4bea3c872a3768ec8ec8e913ab1ec3a82d, [124, 126, 129]),
  (0x1b573ab60544fc8a8eaec0dd5f92a31527, 0x4a41e094ad6f87dad4a41e094ad6f87dad, [124, 126, 129]),
  (0x1b573ab606d5cead8e4a8c549f92a31527, 0x4a41e094ad6f87dad4a41e094ad6f87dad, [124, 126, 129]),
  (0x1b573ab6392a315271b573ab6392a31527, 0x4a41e094929078252b5be1f6b6d6f87dad, [124, 126, 129]),
  (0x1c52128e071484a38e3aded71f8eb7b5c7, 0x6e78b8625b9e2e1896e78b8625b9e2e189, [87, 106, 112])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch32_ok : batch32.all check = true := by decide

private def batch33 : List (Nat × Nat × List Nat) := [
  (0x1d89b13fd783b1bc4dc2723e1403726e47, 0x48c9c185a5e7c6ced48c9c185a5e7c6ced, [114, 118, 125]),
  (0x1db41ba859cf7bce698c210c65ea27d247, 0x26474766c991d1d9b26474766c991d1d9b, [119, 123, 126]),
  (0x1db41ba85ea27d2471db41ba85ea27d247, 0x26474766c991d1d9b26474766c991d1d9b, [119, 123, 126]),
  (0x1db41ba8615d82db8e24be4579ea27d247, 0x26474766c991d1d9b26474766c991d1d9b, [119, 123, 126]),
  (0x1db41ba8663084319673def399ea27d247, 0x26474766c991d1d9b26474766c991d1d9b, [119, 123, 126]),
  (0x300f0c3f30c3c303333f3c3cf303cf0ff3, 0x5555555556a99aa6aa9aa66a9555555555, [60, 120]),
  (0x300ffc0333fc00ff3300ffc0333fc00ff3, 0x554104144a79f756f0951061add7df7d55, [111, 115, 117]),
  (0x300ffc0333fc00ff3300ffc0333fc00ff3, 0x557df7d77a4904560f95df6da114104155, [113, 117, 119])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch33_ok : batch33.all check = true := by decide

private def batch34 : List (Nat × Nat × List Nat) := [
  (0x3030c0ffc00fcf3f33030c0ffc00fcf3f3, 0x5501011154440405555fdfddd5777f7f55, [103, 109, 117]),
  (0x3030c0ffc00fcf3f33030c0ffc00fcf3f3, 0x55fdfddd5777f7f5555010111544404055, [105, 111, 119]),
  (0x30cffcc333cc00cf330cffcc333cc00cf3, 0x54110540000000000ffffffffffd5f77d5, [111, 115, 121]),
  (0x30cffcc333cc00cf330cffcc333cc00cf3, 0x54110540003f0cc3f03ccf03fffd5f77d5, [111, 115, 121]),
  (0x30cffcc333cc00cf330cffcc333cc00cf3, 0x57ddf57fffc0f33c0fc330fc0001504415, [113, 117, 123]),
  (0x30cffcc333cc00cf330cffcc333cc00cf3, 0x57ddf57ffffffffff00000000001504415, [113, 117, 123]),
  (0x30ff3fc333c0300f330ff3fc333c0300f3, 0x5555045105555555555555555f75df5555, [33, 99, 132]),
  (0x3104479d5461ddf733104479d5461ddf73, 0x567b8865559ee2195567b8865559ee2195, [116, 121, 127])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch34_ok : batch34.all check = true := by decide

private def batch35 : List (Nat × Nat × List Nat) := [
  (0x3104479d5820cc1069f7ccfbe5461ddf73, 0x567b8865559ee2195567b8865559ee2195, [116, 121, 127]),
  (0x3104479d67df33ef9608330419461ddf73, 0x567b8865559ee2195567b8865559ee2195, [116, 121, 127]),
  (0x3104479d6b9e2208ccefbb8629461ddf73, 0x567b8865559ee2195567b8865559ee2195, [116, 121, 127]),
  (0x314fac8edea0d81e9687e4fa848eca0d73, 0x56b6e358dfcf3dcf710c430c04e5389295, [120, 125, 127]),
  (0x3154758198b185ef69085e72e67e51d573, 0x53bb313c662f96f271b0960b99c3732235, [114, 121, 125]),
  (0x32a85e2d633a1a6be829a7a3394b85eab3, 0x50a35e440227ac50aaf5ca1bbfdd853af5, [120, 125, 127]),
  (0x32e42131a737bd8b332e42131a737bd8b3, 0x5a8430840210c215aa57bcf7bfdef3dea5, [113, 116, 118]),
  (0x3314477d281200d13374ffb7eb411dd733, 0x5568ee647d97c76e17891c1641d988e955, [112, 121, 123])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch35_ok : batch35.all check = true := by decide

private def batch36 : List (Nat × Nat × List Nat) := [
  (0x333333333330f0f30f30f0f33333333333, 0x55aa55a555a55aa5555aa55a555a55aa55, [62, 124]),
  (0x333333cccc33cc333333cc33cccc333333, 0x55505555505050f55550f5f5f55555f555, [45, 87, 132]),
  (0x333c3fcfc0c03c333333c3fcfc0c03c333, 0x5a565565656a96a6699a96a959595595a5, [95, 105, 117]),
  (0x333cc3c333c3cc333333cc3c333c3cc333, 0x5555555f55fff55f550550005505555555, [43, 89, 132]),
  (0x333fc030ffc3c0cf0f0cfc3c00f3fc0333, 0x55a56965a59695a5555a56965a59695a55, [62, 124]),
  (0x3353555335353353553533535335553533, 0x55aa5aaaaaaa5aa5555aa5aaaaaaa5aa55, [106, 113, 125]),
  (0x3353555335555335555335555335553533, 0x55aa5aaaaaaa5aa5555aa5aaaaaaa5aa55, [106, 113, 125]),
  (0x3354b54cccd52d5333354b54cccd52d533, 0x50a3408fc0efd3af550a3408fc0efd3af5, [108, 115, 121])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch36_ok : batch36.all check = true := by decide

private def batch37 : List (Nat × Nat × List Nat) := [
  (0x3354b54cccd52d5333354b54cccd52d533, 0x50a3408fd4c7038caace3f1cd40efd3af5, [108, 115, 121]),
  (0x3354b54cccd52d5333354b54cccd52d533, 0x50a3408feb38fc735531c0e3280efd3af5, [108, 115, 121]),
  (0x3354b54cccd52d5333354b54cccd52d533, 0x50a3408fff102c50aaf5cbf7000efd3af5, [108, 115, 121]),
  (0x33df4ac3cf246b1d174729db0c3cad0433, 0x5f6cb24157db2c9055f6cb24157db2c905, [116, 119, 120]),
  (0x33df4ac3f0db94e2e8b8d624f03cad0433, 0x5f6cb24157db2c9055f6cb24157db2c905, [116, 119, 120]),
  (0x348e3f8157e038ed3348e3f8157e038ed3, 0x593392640511e6722bb198775fd9b63365, [119, 122, 129]),
  (0x3553533335533333553333355333353553, 0x5a5aa5555555aa5a55a5aa5555555aa5a5, [110, 115, 127]),
  (0x3593e3da3a43836533593e3da3a4383653, 0x58eab8905f6e2a8e558eab8905f6e2a8e5, [120, 123, 129])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch37_ok : batch37.all check = true := by decide

private def batch38 : List (Nat × Nat × List Nat) := [
  (0x359d32cc3ccb34653359d32cc3ccb34653, 0x5a20011696880045aa5dffee96977ffba5, [124, 127, 129]),
  (0x375c18dc86dba7f3cc301a249ec4e7c513, 0x59e0c0bd342fcf86559e0c0bd342fcf865, [120, 123, 129]),
  (0x3f4e09f1c706f8d033f4e09f1c706f8d03, 0x55a78b081b7daa63cc39aa4127ef2e1a55, [116, 118, 123])
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch38_ok : batch38.all check = true := by decide

def cases : List (Nat × Nat × List Nat) :=
  batch0 ++
  batch1 ++
  batch2 ++
  batch3 ++
  batch4 ++
  batch5 ++
  batch6 ++
  batch7 ++
  batch8 ++
  batch9 ++
  batch10 ++
  batch11 ++
  batch12 ++
  batch13 ++
  batch14 ++
  batch15 ++
  batch16 ++
  batch17 ++
  batch18 ++
  batch19 ++
  batch20 ++
  batch21 ++
  batch22 ++
  batch23 ++
  batch24 ++
  batch25 ++
  batch26 ++
  batch27 ++
  batch28 ++
  batch29 ++
  batch30 ++
  batch31 ++
  batch32 ++
  batch33 ++
  batch34 ++
  batch35 ++
  batch36 ++
  batch37 ++
  batch38

theorem checked : cases.all check = true := by
  simp only [cases,List.all_append, batch0_ok, batch1_ok, batch2_ok, batch3_ok, batch4_ok, batch5_ok, batch6_ok, batch7_ok, batch8_ok, batch9_ok, batch10_ok, batch11_ok, batch12_ok, batch13_ok, batch14_ok, batch15_ok, batch16_ok, batch17_ok, batch18_ok, batch19_ok, batch20_ok, batch21_ok, batch22_ok, batch23_ok, batch24_ok, batch25_ok, batch26_ok, batch27_ok, batch28_ok, batch29_ok, batch30_ok, batch31_ok, batch32_ok, batch33_ok, batch34_ok, batch35_ok, batch36_ok, batch37_ok, batch38_ok, Bool.and_self]

theorem no_binary_pair (s t : Nat) (ks : List Nat) (h : (s,t,ks) ∈ cases) :
    MajoritySigns.Excluded 136 s t ∧ MajoritySigns.Excluded 136 t s := by
  have ok := List.all_eq_true.mp checked _ h
  have bad := reject_original 136 (by decide) s t ks ok
  exact ⟨bad, MajoritySigns.swap _ _ _ bad⟩

#print axioms no_binary_pair
end ShortSigns136
