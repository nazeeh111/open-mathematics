import Cyclic

/-! Numerical input only. The permutations through 79 are transcribed
from the Trlstanc collection (feb33ce1), including earlier contributors.
The order-85 permutation is from retiredrats (5d3c2d4f). The proofs below
use the checker in Cyclic.lean. See the project notes for provenance. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Balance

/-- Little-endian, one byte per rank. Nat primitives keep kernel evaluation small. -/
def unpack (x i : ℕ) : ℕ := Nat.mod (Nat.div x (Nat.pow 256 i)) 256

theorem order1 : Attains 1 := by
  apply Cyclic.sound (by decide) (unpack 0x0)
  decide +kernel

theorem order4 : Attains 4 := by
  apply Cyclic.sound (by decide) (unpack 0x30201)
  decide +kernel

theorem order7 : Attains 7 := by
  apply Cyclic.sound (by decide) (unpack 0x6040205000103)
  decide +kernel

theorem order10 : Attains 10 := by
  apply Cyclic.sound (by decide) (unpack 0x1030805020906070004)
  decide +kernel

theorem order13 : Attains 13 := by
  apply Cyclic.sound (by decide) (unpack 0xc08070309040b02000605010a)
  decide +kernel

theorem order16 : Attains 16 := by
  apply Cyclic.sound (by decide) (unpack 0x50e0c020f0407030a09080001060b0d)
  decide +kernel

theorem order19 : Attains 19 := by
  apply Cyclic.sound (by decide) (unpack 0x120f030e070506010c041008090a110b0d02)
  decide +kernel

theorem order22 : Attains 22 := by
  apply Cyclic.sound (by decide) (unpack 0x3111301050b0a060d070015020f090e10120c140804)
  decide +kernel

theorem order25 : Attains 25 := by
  apply Cyclic.sound (by decide) (unpack 0xe0a110110160f091206171402050c15130d180407000b0803)
  decide +kernel

theorem order28 : Attains 28 := by
  apply Cyclic.sound (by decide) (unpack 0x11b181012071a0a02111300030905190b0804170f15140e0c0d0616)
  decide +kernel

theorem order31 : Attains 31 := by
  apply Cyclic.sound (by decide) (unpack 0x181a17100f0003090d04120c1d08150b0a02161c1306071b05141e0119110e)
  decide +kernel

theorem order34 : Attains 34 := by
  apply Cyclic.sound (by decide) (unpack 0x618171f02160904150e0f1a0c210103080d1b00071019051d20121e1113141c0a0b)
  decide +kernel

theorem order37 : Attains 37 := by
  apply Cyclic.sound (by decide) (unpack 0x18170d162311201d040b130f0512241a1522210903101f1e0e010a001c0614021b080c1907)
  decide +kernel

theorem order40 : Attains 40 := by
  apply Cyclic.sound (by decide) (unpack 0x16271e2406070a250c0e2201261511100418170b031a090d081905201c132321021f1d1b0f001412)
  decide +kernel

theorem order43 : Attains 43 := by
  apply Cyclic.sound (by decide) (unpack 0x131b211f0d2817272420080e25030b00260510062319071e14092a0c1c1d1211010a1a0f18162229150204)
  decide +kernel

theorem order46 : Attains 46 := by
  apply Cyclic.sound (by decide) (unpack 0x1e012608121a241f092d2a18190c0b2b02041b0a051d1522100f0d07032011212928060e25231427131c162c1700)
  decide +kernel

theorem order49 : Attains 49 := by
  apply Cyclic.sound (by decide) (unpack 0x1c232c221a16132403281f20041200061b0a0c1d271e29180b210d01300525170807112d260f2f0e09102a1502192b2e14)
  decide +kernel

theorem order52 : Attains 52 := by
  apply Cyclic.sound (by decide) (unpack 0x2b072a100224161b032127202f05282c1412330906082e1323111a293125220a32300c1f18171c0f041e0e2d19150b0d0001261d)
  decide +kernel

theorem order55 : Attains 55 := by
  apply Cyclic.sound (by decide) (unpack 0x290b251f0c241b14161e2010220e34261828172d0732331c0a2f2312211a03010d0f3506192a02131d30312e08050436091115272c2b00)
  decide +kernel

theorem order58 : Attains 58 := by
  apply Cyclic.sound (by decide) (unpack 0xd391e151f00292f34253005220f01331737322d160e2810272418022a1d200726192c0b351a033138121304090a080c212b06111c2e361b1423)
  decide +kernel

theorem order61 : Attains 61 := by
  apply Cyclic.sound (by decide) (unpack 0x36071d06050d0b112c1231023518011f0f261c20323c150a21081b38330c28240903392e2a0e1e23303b10142f1a3417192227042529132b2d3a371600)
  decide +kernel

theorem order64 : Attains 64 := by
  apply Cyclic.sound (by decide) (unpack 0x17353d19101c0c3b2f093e07152a2c0d0a02260e1a080f21231b2724330032313405141f37162e30033620010b3a392d293f223c0413111d1e1838062b122825)
  decide +kernel

theorem order67 : Attains 67 := by
  apply Cyclic.sound (by decide) (unpack 0x31192528301e1b393d0c2e06052a360e410235271c0a164208401437322c3820343c0b24332b231d120410262115183b29112f3a0309070f1f1a223f130d01173e2d00)
  decide +kernel

theorem order70 : Attains 70 := by
  apply Cyclic.sound (by decide) (unpack 0x32071f1413302b3b082a2218313406333e214410361523111a28393825433a1b292c420f121c092d20410c19260e032e053735270b00013c0a1e403d4524042f3f17021d160d)
  decide +kernel

theorem order73 : Attains 73 := by
  apply Cyclic.sound (by decide) (unpack 0x2544342f0324142705152d0c173b2c432128233a1a190a35480f1001181b162e1c093341300b3c0240383f391d362b2211313d3e08474513290e0737320d2026041f461e42122a0600)
  decide +kernel

theorem order76 : Attains 76 := by
  apply Cyclic.sound (by decide) (unpack 0x2135182d1a292f43442202340f240a283e1b2b491e1c33162a090137150725473b4a30233c201146261419402742001f2c4b48063f083141362e3d12030d39450c32100e04130b173a38051d)
  decide +kernel

theorem order79 : Attains 79 := by
  apply Cyclic.sound (by decide) (unpack 0x3a491b4e2740193e050b112c4c411e1031242307060e3b020d3d302b1d144a0f45171c251f262d47342236293f4b3743042a481218383c0139154221204d2e280833462f1a13160c0935320a440300)
  decide +kernel

theorem order82 : Attains 82 := by
  apply Cyclic.sound (by decide) (unpack 0x2c031c20513239300a0d150607402b331427372d1217492f243e160c193d1025291a364f003b2a474d342e460150450544092142131b0b380e3c4e181e434c230f3f4b351f2622281d413a4a310211084804)
  decide +kernel

theorem order85 : Attains 85 := by
  apply Cyclic.sound (by decide) (unpack 0x40b45093242512e48531834162f104d332c171a151439242d3112110d4c13233f21052636501e022b3d384301004a541f08194e1d204f0f290e37441b302506221c4b3b3e27400741035249353c463a28470c0a2a)
  decide +kernel

theorem order97 : Attains 97 := by
  apply Cyclic.sound (by decide) (unpack 0x3d1f5b35155f1d0c2b1302334b3e5a0d0b3c172f2a265003444d2d2e5949051c283218390a562c3b07125d414c47385e574a4e31525819294306402053015c161e2151370411454208362310140f5422273455604f091b1a24254800463f0e3a30)
  decide +kernel

theorem through85 (n : ℕ) (hm : n % 3 = 1) (hn : n ≤ 85) : Attains n := by
  by_cases h1 : n = 1
  · subst n; exact order1
  by_cases h4 : n = 4
  · subst n; exact order4
  by_cases h7 : n = 7
  · subst n; exact order7
  by_cases h10 : n = 10
  · subst n; exact order10
  by_cases h13 : n = 13
  · subst n; exact order13
  by_cases h16 : n = 16
  · subst n; exact order16
  by_cases h19 : n = 19
  · subst n; exact order19
  by_cases h22 : n = 22
  · subst n; exact order22
  by_cases h25 : n = 25
  · subst n; exact order25
  by_cases h28 : n = 28
  · subst n; exact order28
  by_cases h31 : n = 31
  · subst n; exact order31
  by_cases h34 : n = 34
  · subst n; exact order34
  by_cases h37 : n = 37
  · subst n; exact order37
  by_cases h40 : n = 40
  · subst n; exact order40
  by_cases h43 : n = 43
  · subst n; exact order43
  by_cases h46 : n = 46
  · subst n; exact order46
  by_cases h49 : n = 49
  · subst n; exact order49
  by_cases h52 : n = 52
  · subst n; exact order52
  by_cases h55 : n = 55
  · subst n; exact order55
  by_cases h58 : n = 58
  · subst n; exact order58
  by_cases h61 : n = 61
  · subst n; exact order61
  by_cases h64 : n = 64
  · subst n; exact order64
  by_cases h67 : n = 67
  · subst n; exact order67
  by_cases h70 : n = 70
  · subst n; exact order70
  by_cases h73 : n = 73
  · subst n; exact order73
  by_cases h76 : n = 76
  · subst n; exact order76
  by_cases h79 : n = 79
  · subst n; exact order79
  by_cases h82 : n = 82
  · subst n; exact order82
  by_cases h85 : n = 85
  · subst n; exact order85
  omega

end Balance
