import FromGolay

namespace SignParity

abbrev Edge := Nat × Nat
abbrev Bits := Nat → Bool

def dot (x : Bits) (m : Nat) : Nat → Bool
  | 0 => false
  | i+1 => dot x m i ^^ (m.testBit i && x i)

private theorem xor4 (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem dot_add (x : Bits) (a b N : Nat) :
    dot x (a ^^^ b) N = (dot x a N ^^ dot x b N) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [dot,ih,Nat.testBit_xor]
    rw [←xor4]
    cases a.testBit N <;> cases b.testBit N <;> cases x N <;> rfl

private theorem dot_zero (x : Bits) (N : Nat) : dot x 0 N = false := by
  induction N with
  | zero => rfl
  | succ N ih => simp [dot,ih]

private theorem dot_atom (x : Bits) (i N : Nat) :
    dot x (2^i) N = if i<N then x i else false := by
  induction N with
  | zero => simp [dot]
  | succ N ih =>
    rw [dot,ih,Nat.testBit_two_pow]
    by_cases he : i=N
    · subst i; simp
    · by_cases hi : i<N
      · simp [hi,he,show i<N+1 by omega]
      · simp [hi,he,show ¬i<N+1 by omega]

def key : List Edge → Nat
  | [] => 0
  | (i,j)::es => ((2^i) ^^^ (2^j)) ^^^ key es

def sign (b : Bool) : Int := if b then -1 else 1
def balance (x : Bits) : List Edge → Int
  | [] => 0
  | (i,j)::es => sign (x i)*sign (x j) + balance x es

private def negatives (x : Bits) : List Edge → Nat
  | [] => 0
  | (i,j)::es => (if x i ^^ x j then 1 else 0) + negatives x es

private theorem count_balance (x : Bits) (es : List Edge) :
    balance x es = (es.length : Int) - 2*(negatives x es : Int) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨i,j⟩
    simp only [balance,negatives,List.length_cons,ih]
    cases x i <;> cases x j <;> simp [sign] <;> omega

private theorem mod_step (a b : Bool) (n : Nat) :
    ((a ^^ b) ^^ decide (n%2=1)) =
      decide (((if a ^^ b then 1 else 0)+n)%2=1) := by
  cases a <;> cases b <;> by_cases ht : n%2=1 <;> simp [ht] <;> omega

private theorem neg_parity (x : Bits) (N : Nat) (es : List Edge)
    (h : ∀ e ∈ es, e.1<N ∧ e.2<N) :
    dot x (key es) N = decide (negatives x es % 2 = 1) := by
  induction es with
  | nil => simp [key,negatives,dot_zero]
  | cons e es ih =>
    rcases e with ⟨i,j⟩
    have hb := h (i,j) (by simp)
    simp only [key,negatives,dot_add,dot_atom,if_pos hb.1,if_pos hb.2]
    rw [ih (by intro a ha; exact h a (by simp [ha]))]
    exact mod_step _ _ _

def edges (m off k : Nat) (indices : List Nat) : List Edge :=
  indices.filterMap fun i =>
    if m.testBit i && m.testBit (i+k) then some (off+i,off+(i+k)) else none

def sparse (m off : Nat) (x : Bits) : Golay.Row :=
  fun i => if m.testBit i then sign (x (off+i)) else 0

private theorem edges_balance (m off k : Nat) (is' : List Nat) (x : Bits) :
    balance x (edges m off k is') =
      (is'.map fun i => sparse m off x i * sparse m off x (i+k)).sum := by
  induction is' with
  | nil => rfl
  | cons i is' ih =>
    cases h1 : m.testBit i <;> cases h2 : m.testBit (i+k) <;>
      simp [edges,sparse,h1,h2,balance] at ih ⊢ <;> omega

private theorem append_balance (x : Bits) (es fs : List Edge) :
    balance x (es ++ fs) = balance x es + balance x fs := by
  induction es with
  | nil => simp [balance]
  | cons e es ih =>
    rcases e with ⟨i,j⟩
    simp [balance,ih,Int.add_assoc]

def atLag (n u v k : Nat) :=
  edges u 0 k (List.range (n-k)) ++ edges v n k (List.range (n-k))

def chosen (n u v : Nat) (ks : List Nat) := ks.flatMap (atLag n u v)

private theorem chosen_zero (n u v : Nat) (ks : List Nat) (x : Bits)
    (hks : ∀ k ∈ ks, 0<k ∧ k<n)
    (comp : Golay.complementary n (sparse u 0 x) (sparse v n x)) :
    balance x (chosen n u v ks) = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change balance x (atLag n u v k ++ chosen n u v ks) = 0
    rw [append_balance, ih (by intro j hj; exact hks j (by simp [hj])),Int.add_zero]
    rw [atLag,append_balance,edges_balance,edges_balance]
    exact comp k (hks k (by simp)).1 (hks k (by simp)).2

/-- Toggle parity at a vertex in the list of odd incidences. All integers
compared by the concrete replay are small vertex indices. -/
private def toggle (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j::js => if i=j then js else j :: toggle i js

private def vertexKey : List Nat → Nat
  | [] => 0
  | i::rest => 2^i ^^^ vertexKey rest

private theorem toggle_key (i : Nat) (js : List Nat) :
    vertexKey (toggle i js) = (2^i ^^^ vertexKey js) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    by_cases he : i=j
    · subst i; simp [toggle,vertexKey,←Nat.xor_assoc]
    · simp only [toggle,if_neg he,vertexKey,ih,←Nat.xor_assoc]
      rw [Nat.xor_comm (2^j) (2^i)]

private def oddVertices : List Edge → List Nat
  | [] => []
  | (i,j)::es => toggle i (toggle j (oddVertices es))

private theorem vertex_check (es : List Edge) : vertexKey (oddVertices es) = key es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨i,j⟩
    simp [oddVertices,toggle_key,key,ih,Nat.xor_assoc]

/-- A replayable parity contradiction: the vertex incidences are all even
while exactly two modulo four edges were selected. The two rows have
independently chosen signs because they use disjoint address ranges in x. -/
def certified (n u v : Nat) (ks : List Nat) : Bool :=
  let es := chosen n u v ks
  ks.all (fun k => decide (0<k ∧ k<n)) &&
  es.all (fun e => decide (e.1<2*n ∧ e.2<2*n)) &&
  (oddVertices es).isEmpty && decide (es.length % 4 = 2)

theorem rejection (n u v : Nat) (ks : List Nat)
    (cert : certified n u v ks = true) (x : Bits) :
    ¬Golay.complementary n (sparse u 0 x) (sparse v n x) := by
  simp only [certified,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at cert
  intro comp
  obtain ⟨⟨⟨hks,hb⟩,hk⟩,hlen⟩ := cert
  have hz := chosen_zero n u v ks x hks comp
  rw [count_balance] at hz
  have hp := neg_parity x (2*n) (chosen n u v ks) hb
  have he := vertex_check (chosen n u v ks)
  rw [List.isEmpty_iff.mp hk] at he
  change 0 = key (chosen n u v ks) at he
  rw [←he,dot_zero] at hp
  have noOdd : ¬negatives x (chosen n u v ks) % 2 = 1 := by simpa using hp.symm
  omega

#print axioms rejection
private theorem corr_agree (n k : Nat) (f g : Golay.Row) (h : ∀ i, i<n → f i=g i) :
    Golay.corr n k f = Golay.corr n k g := by
  unfold Golay.corr
  congr 1
  apply List.map_congr_left
  intro i hi
  have hb := List.mem_range.mp hi
  rw [h i (by omega),h (i+k) (by omega)]

private theorem sign_lookup (a b c d : Int)
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1)
    (hm : a=b ↔ c≠d) :
    let p := (a+b)/2
    let r := (c-d)/2
    let u := (p+r)/2
    let v := (p-r)/2
    let s := decide (a=b)
    let t := decide (a=d)
    (if s ^^ (s && t) then sign (decide (u = -1)) else 0) = u ∧
    (if s && t then sign (decide (v = -1)) else 0) = v := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> first | decide | simp_all

/-- Reject an agreement pattern of an original pair of binary rows.
The two input masks specify agreement with Y and with its full-width reversal.
Each signed coefficient in the half-split is then determined by the rows. -/
theorem reject_original (n : Nat) (hn : 1<n) (s t : Nat) (ks : List Nat)
    (cert : certified n (s ^^^ (s &&& t)) (s &&& t) ks = true) (x y : Golay.Row)
    (hx : Golay.binary n x) (hy : Golay.binary n y)
    (hs : ∀ i, i<n → s.testBit i = decide (x i=y i))
    (ht : ∀ i, i<n → t.testBit i = decide (x i=y (n-1-i))) :
    ¬Golay.complementary n x y := by
  intro comp
  let u := FromGolay.Urow n x y
  let v := FromGolay.Vrow n x y
  let bits : Bits := fun i => if i<n then decide (u i = -1) else decide (v (i-n) = -1)
  have hh (i : Nat) (hi : i<n) :
      sparse (s ^^^ (s &&& t)) 0 bits i = u i ∧ sparse (s &&& t) n bits i = v i := by
    have j : n-1-i<n := by omega
    have hi' : i ≤ n-1 := by omega
    have z := sign_lookup (x i) (y i) (x (n-1-i)) (y (n-1-i))
      (hx i hi) (hy i hi) (hx _ j) (hy _ j) (Golay.mirror_agreement n hn x y hx hy comp i hi)
    simp only [sparse,bits,Nat.zero_add,if_pos hi,if_neg (show ¬n+i<n by omega),
      Nat.add_sub_cancel_left,Nat.testBit_xor,Nat.testBit_and,hs i hi,ht i hi]
    simpa only [u,v,FromGolay.Urow,FromGolay.Vrow,FromGolay.leftHalf,FromGolay.rightHalf,
      FromGolay.reflect,GolaySelector.intReverse,if_pos hi,if_pos hi'] using z
  apply rejection _ _ _ _ cert bits
  intro k hk hk'
  rw [corr_agree n k _ u (fun i hi => (hh i hi).1),
      corr_agree n k _ v (fun i hi => (hh i hi).2)]
  have h := FromGolay.quadruple_corr n hn x y hx hy comp k
  rw [comp k hk hk'] at h
  change Golay.corr n k (FromGolay.Urow n x y) + Golay.corr n k (FromGolay.Vrow n x y) = 0
  omega

#print axioms reject_original

-- BEGIN GENERATED CERTIFICATES

set_option Elab.async false

private def check106 : Nat × Nat × List Nat → Bool := fun (s,t,ks) =>
  certified 106 (s ^^^ (s &&& t)) (s &&& t) ks

private def batch106_0 : List (Nat × Nat × List Nat) := [
  (0x9617c1b82e47a8762f89f05e5b, 0x1deaa11ffffffffff, [4, 6, 7, 8, 15, 16, 19, 22, 27, 29, 34, 38, 39, 40, 41, 43, 45, 48, 49, 51, 52, 56, 57, 58, 59]),
  (0x79c8de5613b187ffffff, 0x4bfcc089deacab2a11bbf300b7, [11, 21, 23, 25, 27, 28, 29, 30, 33, 40, 41, 42, 43, 45, 46, 49, 53, 57, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 71, 74, 75]),
  (0xa471a78a48462e77b6b869c76b, 0x5b216a04199f7ea5ec97fff, [84, 85, 87]),
  (0x762c3266cf2e47ffffff, 0x9886d11092f2d2c2dbddd27b9b, [15, 17, 18, 21, 26, 29, 31, 38, 39, 42, 45, 46, 50, 53, 54, 56, 57, 59, 63, 64, 71, 75, 76])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_0_ok : batch106_0.all check106 = true := by decide

private def batch106_1 : List (Nat × Nat × List Nat) := [
  (0x75f88f1747bd2d08745c3b8147, 0x91af66209da2e91bee6429dbf, [16, 20, 25, 40, 41, 43, 44, 48, 53, 57, 59, 61, 62, 63, 66, 68, 72, 73, 79, 82, 83, 84, 85, 86, 87, 88, 91, 92]),
  (0x9862c79f3eb1e1ca0c1872e79b, 0xe25fa816e3ffffffff, [10, 15, 16, 17, 18, 21, 22, 24, 25, 26, 29, 32, 36, 40, 41, 42, 43, 44, 46, 47, 48, 50, 51, 54, 55, 57, 61, 62, 65]),
  (0xc415f38bc90de13db0b8c15f73, 0x28d3afffffffffff, [7, 8, 9, 10, 13, 20, 22, 23, 25, 26, 27, 29, 31, 32, 39, 41, 42, 47, 49, 50, 51, 53, 54, 55]),
  (0x292a6cc658cf9833967326adaf, 0xc83e6a21141f5deea60fb3ff, [9, 20, 21, 35, 36, 41, 45, 47, 48, 55, 56, 57, 60, 61, 63, 64, 66, 67, 70, 71, 73, 75, 78, 82, 83, 84, 86, 88, 89, 90])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_1_ok : batch106_1.all check106 = true := by decide

private def batch106_2 : List (Nat × Nat × List Nat) := [
  (0x2ae7d03c77155c470fd062aff, 0xc4ae4467762b73ffffff, [16, 19, 21, 26, 28, 30, 32, 34, 35, 36, 40, 41, 44, 45, 46, 47, 49, 50, 51, 54, 56, 57, 60, 61, 62, 63, 64, 65, 71]),
  (0x9f8463ba304256f7ce88e7781b, 0xe981d1f9a3ffffffff, [3, 14, 16, 20, 21, 25, 27, 28, 29, 30, 34, 35, 36, 37, 40, 44, 47, 49, 52, 56, 60, 62, 65, 66, 69]),
  (0x116dfe67fb8be0b880660125df, 0x9ef13e660dc21bffffff, [20, 22, 26, 31, 32, 33, 34, 36, 38, 40, 43, 51, 52, 53, 54, 55, 57, 58, 59, 62, 63, 65, 66, 67, 70, 71, 73]),
  (0x25eeedec9d2d1b2122216fff, 0x7d1483768ef364c23a44fb5d07, [5, 38, 47, 54, 55, 58, 59, 61, 62, 65, 69, 72, 75, 77, 81, 83, 84, 85, 86, 87, 90])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_2_ok : batch106_2.all check106 = true := by decide

private def batch106_3 : List (Nat × Nat × List Nat) := [
  (0x91af66209da2e91bee6429dbf, 0x75f88f1747bd2d08745c3b8147, [16, 20, 25, 40, 41, 43, 44, 48, 53, 57, 59, 61, 62, 63, 66, 68, 72, 73, 79, 82, 83, 84, 85, 86, 87, 88, 91, 92]),
  (0xcccccccccccc57333333333333, 0x2bc2bc2bc2bc2f0af0af0af0af, [18, 30, 31, 34, 36, 39, 69, 77, 81, 83, 86, 89]),
  (0xd5340c9b3f4d53ffffff, 0x16719604ed671c65237e59c65f, [14, 18, 22, 23, 25, 29, 34, 35, 37, 40, 43, 44, 45, 51, 53, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 70]),
  (0x9886d11092f2d2c2dbddd27b9b, 0x762c3266cf2e47ffffff, [15, 17, 18, 21, 26, 29, 31, 38, 39, 42, 45, 46, 50, 53, 54, 56, 57, 59, 63, 64, 71, 75, 76])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_3_ok : batch106_3.all check106 = true := by decide

private def batch106_4 : List (Nat × Nat × List Nat) := [
  (0xc83e6a21141f5deea60fb3ff, 0x292a6cc658cf9833967326adaf, [9, 20, 21, 35, 36, 41, 45, 47, 48, 55, 56, 57, 60, 61, 63, 64, 66, 67, 70, 71, 73, 75, 78, 82, 83, 84, 86, 88, 89, 90]),
  (0xcd5b191fb9862e79881d9c9533, 0x14ab5fffffffffff, [1, 2, 6, 10, 11, 12, 14, 17, 21, 23, 25, 26, 28, 31, 32, 35, 36, 39, 40, 41, 42, 43, 46, 47, 49, 51, 53, 54]),
  (0x7a32162e2e5ece87fffff, 0x182e81ba04e1e37e89fa2f9ff, [13, 16, 17, 18, 19, 23, 28, 38, 39, 40, 41, 42, 44, 46, 48, 50, 54, 55, 57, 59, 61, 62, 67, 68, 70, 71]),
  (0x4106cd0ab356e254cabd327df7, 0xfc02c3185269a6d79cf2ff03f, [23, 28, 30, 31, 35, 39, 41, 46, 49, 51, 52, 60, 61, 64, 68, 73, 74, 76, 77, 78, 79, 80, 83, 91, 94, 95])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_4_ok : batch106_4.all check106 = true := by decide

private def batch106_5 : List (Nat × Nat × List Nat) := [
  (0x83526e06b0067fca7e26d4fbf, 0x8347d074fbffffffff, [13, 20, 28, 29, 31, 33, 34, 36, 38, 39, 41, 42, 44, 45, 46, 47, 48, 51, 53, 55, 56, 58, 59, 60, 61, 64, 65]),
  (0xd56fe2f1d68067fa51c2e02553, 0x294822efb5affffffff, [10, 14, 23, 26, 27, 28, 32, 33, 36, 37, 38, 40, 43, 44, 45, 46, 49, 53, 56, 58, 59, 61, 63, 66, 68, 70, 71]),
  (0x1ad4d2722a78b54b86aec6d3529, 0x1f1de4aa33931cd8ceab611c1f, [71, 72, 74, 75, 77, 81, 82, 88, 90, 91, 95, 98]),
  (0xd8ff491938dd2d138d9db40393, 0x2f1a1e290b3b2c8cbdae1e9c2f, [70, 77, 78, 85, 93, 94, 95])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_5_ok : batch106_5.all check106 = true := by decide

private def batch106_6 : List (Nat × Nat × List Nat) := [
  (0x32bee4ba8b620acffffff, 0x214e78bae424d36f628b8635ef, [13, 16, 17, 19, 27, 31, 35, 39, 41, 44, 47, 50, 51, 52, 54, 56, 60, 61, 62, 63, 66, 67, 68, 71, 72, 73, 74, 75, 77]),
  (0x56862b21f15c5715c1ecae7a57, 0x3d0ffffffffffff, [46, 47, 48, 50, 52, 54]),
  (0xca1113d0dddeb3ffffff, 0x168fd7d4e128da93ade350503a5, [13, 14, 16, 23, 25, 26, 29, 30, 33, 40, 42, 43, 46, 47, 48, 49, 50, 54, 56, 62, 63, 64, 65, 66, 67, 68, 75, 76, 78]),
  (0xd1d94cd1d94cd33591d33591d3, 0x165ffffffffffff, [2, 4, 5, 6, 10, 15, 16, 17, 21, 25, 27, 28, 30, 31, 37, 39, 42, 46, 48])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_6_ok : batch106_6.all check106 = true := by decide

private def batch106_7 : List (Nat × Nat × List Nat) := [
  (0x3b6fd2ed8f34ab4c3922d0248f, 0x47a877ffffffffff, [8, 9, 15, 16, 17, 18, 21, 23, 30, 39, 40, 42, 45, 46, 50, 52, 53, 56, 57]),
  (0x58d634d1c7c7a87071d34e5397, 0x349927256c6d9b4ffffff, [4, 22, 25, 32, 35, 41, 42, 43, 44, 46, 48, 50, 52, 53, 56, 57, 61, 63, 66, 68, 69, 74, 75, 76, 77, 78]),
  (0xc4ae4467762b73ffffff, 0x2ae7d03c77155c470fd062aff, [16, 19, 21, 26, 28, 30, 32, 34, 35, 36, 40, 41, 44, 45, 46, 47, 49, 50, 51, 54, 56, 57, 60, 61, 62, 63, 64, 65, 71]),
  (0xd9fd9ba88f99e1983ba8990193, 0x3d48e3b50fffffffff, [5, 10, 14, 17, 18, 22, 23, 24, 29, 31, 34, 36, 37, 39, 40, 42, 43, 44, 45, 46, 47, 48, 53, 55, 57, 58, 59, 60, 64, 65])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_7_ok : batch106_7.all check106 = true := by decide

private def batch106_8 : List (Nat × Nat × List Nat) := [
  (0x17beaa95d1dba891d15aaa085f, 0xc4ae2b73fffffffff, [3, 5, 12, 14, 16, 18, 20, 24, 27, 28, 29, 30, 31, 36, 40, 41, 42, 43, 45, 46, 47, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 62]),
  (0x3f95d5ef4b48e3b4b42151580f, 0x22effffffffffff, [1, 3, 6, 7, 9, 13, 16, 21, 23, 24, 25, 26, 31, 32, 34, 38, 40, 41, 42, 45, 46, 48, 50, 52, 53]),
  (0x1f1de4aa33931cd8ceab611c1f, 0x1ad4d2722a78b54b86aec6d3529, [71, 72, 74, 75, 77, 81, 82, 88, 90, 91, 95, 98]),
  (0xf41e5512dd561f43fffff, 0x14ba2d5d10b04677cbdd152e8b5, [12, 21, 23, 38, 40, 42, 43, 46, 55, 56, 59, 60, 61, 65, 66, 68, 69, 70, 73, 74, 76, 77])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_8_ok : batch106_8.all check106 = true := by decide

private def batch106_9 : List (Nat × Nat × List Nat) := [
  (0xb23a31feae76d2462a01ce8ecb, 0x7523426566f4ed47fffff, [67, 68, 69, 70, 72, 73, 74]),
  (0x70f171e4c3a8f361c5c3c7ff, 0x9519d83f0f17545c3c0f919d5b, [4, 17, 19, 26, 28, 32, 37, 44, 45, 47, 51, 55, 57, 68, 72, 75, 77, 79, 82, 84, 86, 87, 89]),
  (0x1621562156215655ee55ee55ee5, 0xd3ffffffffffff, [2, 3, 6, 8, 9, 10, 11, 13, 14, 15, 18, 19, 21, 22, 26, 29, 30, 35, 37, 38, 41, 42, 43, 44, 45, 46, 51]),
  (0x214e78bae424d36f628b8635ef, 0x32bee4ba8b620acffffff, [13, 16, 17, 19, 27, 31, 35, 39, 41, 44, 47, 50, 51, 52, 54, 56, 60, 61, 62, 63, 66, 67, 68, 71, 72, 73, 74, 75, 77])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_9_ok : batch106_9.all check106 = true := by decide

private def batch106_10 : List (Nat × Nat × List Nat) := [
  (0xcc7239fb9118579dd8818ec733, 0xa2be592965ad960aebffff, [2, 13, 15, 17, 18, 24, 26, 27, 38, 43, 44, 48, 50, 51, 52, 58, 61, 62, 64, 65, 69, 70, 72, 76, 77, 80, 81]),
  (0x2bc2bc2bc2bc2f0af0af0af0af, 0xcccccccccccc57333333333333, [18, 30, 31, 34, 36, 39, 69, 77, 81, 83, 86, 89]),
  (0x9519d83f0f17545c3c0f919d5b, 0x70f171e4c3a8f361c5c3c7ff, [4, 17, 19, 26, 28, 32, 37, 44, 45, 47, 51, 55, 57, 68, 72, 75, 77, 79, 82, 84, 86, 87, 89]),
  (0x5b216a04199f7ea5ec97fff, 0xa471a78a48462e77b6b869c76b, [84, 85, 87])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_10_ok : batch106_10.all check106 = true := by decide

private def batch106_11 : List (Nat × Nat × List Nat) := [
  (0x16719604ed671c65237e59c65f, 0xd5340c9b3f4d53ffffff, [14, 18, 22, 23, 25, 29, 34, 35, 37, 40, 43, 44, 45, 51, 53, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 70]),
  (0x4d78c02c8d0965bd3b2ff38537, 0x350266fd4fffffffff, [9, 13, 15, 16, 17, 18, 20, 24, 26, 27, 29, 30, 32, 35, 37, 38, 42, 43, 45, 46, 49, 51, 52, 55, 59, 61, 63, 64, 65]),
  (0xfc02c3185269a6d79cf2ff03f, 0x4106cd0ab356e254cabd327df7, [23, 28, 30, 31, 35, 39, 41, 46, 49, 51, 52, 60, 61, 64, 68, 73, 74, 76, 77, 78, 79, 80, 83, 91, 94, 95]),
  (0x349927256c6d9b4ffffff, 0x58d634d1c7c7a87071d34e5397, [4, 22, 25, 32, 35, 41, 42, 43, 44, 46, 48, 50, 52, 53, 56, 57, 61, 63, 66, 68, 69, 74, 75, 76, 77, 78])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_11_ok : batch106_11.all check106 = true := by decide

private def batch106_12 : List (Nat × Nat × List Nat) := [
  (0xc76f5f08191a9d9fbc142473f, 0x2efc2f022fffffffff, [11, 19, 22, 28, 31, 34, 36, 40, 42, 44, 46, 50, 51, 54, 57, 58, 59, 62, 63]),
  (0xc5c08a8c9f5d65141b3abbf173, 0x29d7b77b98844851afffff, [10, 16, 18, 25, 31, 32, 33, 34, 35, 37, 39, 44, 46, 47, 53, 56, 57, 59, 63, 64, 67, 68, 69, 71, 75, 77, 82, 83]),
  (0x301dc202e85dd117a2fef11fcf, 0x5431cf57fffffffff, [3, 6, 8, 9, 11, 12, 18, 23, 24, 29, 30, 34, 35, 36, 37, 40, 44, 47, 51, 53, 54, 55]),
  (0x7523426566f4ed47fffff, 0xb23a31feae76d2462a01ce8ecb, [67, 68, 69, 70, 72, 73, 74])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_12_ok : batch106_12.all check106 = true := by decide

private def batch106_13 : List (Nat × Nat × List Nat) := [
  (0x1a4ecba0a421ef6be8b2369ff, 0x522ed6522ed7fffffff, [7, 14, 17, 19, 22, 26, 29, 31, 34, 36, 37, 43, 46, 48, 49, 50, 55, 56, 57, 58, 59, 64]),
  (0x9ef13e660dc21bffffff, 0x116dfe67fb8be0b880660125df, [20, 22, 26, 31, 32, 33, 34, 36, 38, 40, 43, 51, 52, 53, 54, 55, 57, 58, 59, 62, 63, 65, 66, 67, 70, 71, 73]),
  (0x1e71e5d161c61fffffff, 0x111f8d2a825c1d1f16faad381dd, [25, 27, 28, 29, 32, 36, 38, 39, 40, 41, 42, 45, 49, 50, 56, 57, 58, 60, 61, 62, 66, 68, 69, 71]),
  (0x29d7b77b98844851afffff, 0xc5c08a8c9f5d65141b3abbf173, [10, 16, 18, 25, 31, 32, 33, 34, 35, 37, 39, 44, 46, 47, 53, 56, 57, 59, 63, 64, 67, 68, 69, 71, 75, 77, 82, 83])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_13_ok : batch106_13.all check106 = true := by decide

private def batch106_14 : List (Nat × Nat × List Nat) := [
  (0xa2be592965ad960aebffff, 0xcc7239fb9118579dd8818ec733, [2, 13, 15, 17, 18, 24, 26, 27, 38, 43, 44, 48, 50, 51, 52, 58, 61, 62, 64, 65, 69, 70, 72, 76, 77, 80, 81]),
  (0xf184c37a39c52d718e84f379c3, 0x55999957fffffffff, [2, 7, 16, 20, 27, 28, 31, 32, 33, 34, 37, 41, 42, 43, 44, 45, 48, 50, 51, 52, 54, 56, 57, 58]),
  (0x17fd24c824dcad2b136fb36d005, 0xccde661333ffffffff, [17, 20, 24, 26, 30, 34, 36, 39, 40, 43, 46, 48, 55, 58, 61, 62, 63, 64, 65, 67, 70]),
  (0xde954abe7884ab7b860ab55a13, 0x2e0abe2ffffffffff, [8, 10, 19, 20, 27, 29, 34, 37, 39, 41, 42, 43, 44, 47, 51, 53, 54, 56, 58, 62, 63])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_14_ok : batch106_14.all check106 = true := by decide

private def batch106_15 : List (Nat × Nat × List Nat) := [
  (0x7d1483768ef364c23a44fb5d07, 0x25eeedec9d2d1b2122216fff, [5, 38, 47, 54, 55, 58, 59, 61, 62, 65, 69, 72, 75, 77, 81, 83, 84, 85, 86, 87, 90]),
  (0x2f1a1e290b3b2c8cbdae1e9c2f, 0xd8ff491938dd2d138d9db40393, [70, 77, 78, 85, 93, 94, 95]),
  (0x285c12ace9a32adf17affff, 0xcd759005e445e177617fd94533, [7, 11, 16, 34, 35, 37, 38, 41, 46, 47, 49, 53, 55, 56, 59, 63, 64, 68, 71, 72, 73, 74, 77, 86]),
  (0x168fd7d4e128da93ade350503a5, 0xca1113d0dddeb3ffffff, [13, 14, 16, 23, 25, 26, 29, 30, 33, 40, 42, 43, 46, 47, 48, 49, 50, 54, 56, 62, 63, 64, 65, 66, 67, 68, 75, 76, 78])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_15_ok : batch106_15.all check106 = true := by decide

private def batch106_16 : List (Nat × Nat × List Nat) := [
  (0x182e81ba04e1e37e89fa2f9ff, 0x7a32162e2e5ece87fffff, [13, 16, 17, 18, 19, 23, 28, 38, 39, 40, 41, 42, 44, 46, 48, 50, 54, 55, 57, 59, 61, 62, 67, 68, 70, 71]),
  (0x111f8d2a825c1d1f16faad381dd, 0x1e71e5d161c61fffffff, [25, 27, 28, 29, 32, 36, 38, 39, 40, 41, 42, 45, 49, 50, 56, 57, 58, 60, 61, 62, 66, 68, 69, 71]),
  (0x4bfcc089deacab2a11bbf300b7, 0x79c8de5613b187ffffff, [11, 21, 23, 25, 27, 28, 29, 30, 33, 40, 41, 42, 43, 45, 46, 49, 53, 57, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 71, 74, 75]),
  (0x7fc01e1ff007fffffff, 0x154aaa552aa97545aaad56aab55, [14, 16, 23, 25, 40, 42, 45, 47, 49, 51, 54, 56])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_16_ok : batch106_16.all check106 = true := by decide

private def batch106_17 : List (Nat × Nat × List Nat) := [
  (0x522ed6522ed7fffffff, 0x1a4ecba0a421ef6be8b2369ff, [7, 14, 17, 19, 22, 26, 29, 31, 34, 36, 37, 43, 46, 48, 49, 50, 55, 56, 57, 58, 59, 64]),
  (0x14ba2d5d10b04677cbdd152e8b5, 0xf41e5512dd561f43fffff, [12, 21, 23, 38, 40, 42, 43, 46, 55, 56, 59, 60, 61, 65, 66, 68, 69, 70, 73, 74, 76, 77]),
  (0x294822efb5affffffff, 0xd56fe2f1d68067fa51c2e02553, [10, 14, 23, 26, 27, 28, 32, 33, 36, 37, 38, 40, 43, 44, 45, 46, 49, 53, 56, 58, 59, 61, 63, 66, 68, 70, 71]),
  (0xcd759005e445e177617fd94533, 0x285c12ace9a32adf17affff, [7, 11, 16, 34, 35, 37, 38, 41, 46, 47, 49, 53, 55, 56, 59, 63, 64, 68, 71, 72, 73, 74, 77, 86])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_17_ok : batch106_17.all check106 = true := by decide

private def batch106_18 : List (Nat × Nat × List Nat) := [
  (0xe981d1f9a3ffffffff, 0x9f8463ba304256f7ce88e7781b, [3, 14, 16, 20, 21, 25, 27, 28, 29, 30, 34, 35, 36, 37, 40, 44, 47, 49, 52, 56, 60, 62, 65, 66, 69]),
  (0xe25fa816e3ffffffff, 0x9862c79f3eb1e1ca0c1872e79b, [10, 15, 16, 17, 18, 21, 22, 24, 25, 26, 29, 32, 36, 40, 41, 42, 43, 44, 46, 47, 48, 50, 51, 54, 55, 57, 61, 62, 65]),
  (0xccde661333ffffffff, 0x17fd24c824dcad2b136fb36d005, [17, 20, 24, 26, 30, 34, 36, 39, 40, 43, 46, 48, 55, 58, 61, 62, 63, 64, 65, 67, 70]),
  (0x8347d074fbffffffff, 0x83526e06b0067fca7e26d4fbf, [13, 20, 28, 29, 31, 33, 34, 36, 38, 39, 41, 42, 44, 45, 46, 47, 48, 51, 53, 55, 56, 58, 59, 60, 61, 64, 65])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_18_ok : batch106_18.all check106 = true := by decide

private def batch106_19 : List (Nat × Nat × List Nat) := [
  (0x3d48e3b50fffffffff, 0xd9fd9ba88f99e1983ba8990193, [5, 10, 14, 17, 18, 22, 23, 24, 29, 31, 34, 36, 37, 39, 40, 42, 43, 44, 45, 46, 47, 48, 53, 55, 57, 58, 59, 60, 64, 65]),
  (0x350266fd4fffffffff, 0x4d78c02c8d0965bd3b2ff38537, [9, 13, 15, 16, 17, 18, 20, 24, 26, 27, 29, 30, 32, 35, 37, 38, 42, 43, 45, 46, 49, 51, 52, 55, 59, 61, 63, 64, 65]),
  (0x2efc2f022fffffffff, 0xc76f5f08191a9d9fbc142473f, [11, 19, 22, 28, 31, 34, 36, 40, 42, 44, 46, 50, 51, 54, 57, 58, 59, 62, 63]),
  (0xc4ae2b73fffffffff, 0x17beaa95d1dba891d15aaa085f, [3, 5, 12, 14, 16, 18, 20, 24, 27, 28, 29, 30, 31, 36, 40, 41, 42, 43, 45, 46, 47, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 62])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_19_ok : batch106_19.all check106 = true := by decide

private def batch106_20 : List (Nat × Nat × List Nat) := [
  (0x55999957fffffffff, 0xf184c37a39c52d718e84f379c3, [2, 7, 16, 20, 27, 28, 31, 32, 33, 34, 37, 41, 42, 43, 44, 45, 48, 50, 51, 52, 54, 56, 57, 58]),
  (0x5431cf57fffffffff, 0x301dc202e85dd117a2fef11fcf, [3, 6, 8, 9, 11, 12, 18, 23, 24, 29, 30, 34, 35, 36, 37, 40, 44, 47, 51, 53, 54, 55]),
  (0x1554aaa2aad5555552aaeaab555, 0x3ffe000ffffffffff, [26, 38, 64]),
  (0x3ffe000ffffffffff, 0x1554aaa2aad5555552aaeaab555, [26, 38, 64])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_20_ok : batch106_20.all check106 = true := by decide

private def batch106_21 : List (Nat × Nat × List Nat) := [
  (0x2e0abe2ffffffffff, 0xde954abe7884ab7b860ab55a13, [8, 10, 19, 20, 27, 29, 34, 37, 39, 41, 42, 43, 44, 47, 51, 53, 54, 56, 58, 62, 63]),
  (0x1deaa11ffffffffff, 0x9617c1b82e47a8762f89f05e5b, [4, 6, 7, 8, 15, 16, 19, 22, 27, 29, 34, 38, 39, 40, 41, 43, 45, 48, 49, 51, 52, 56, 57, 58, 59]),
  (0x47a877ffffffffff, 0x3b6fd2ed8f34ab4c3922d0248f, [8, 9, 15, 16, 17, 18, 21, 23, 30, 39, 40, 42, 45, 46, 50, 52, 53, 56, 57]),
  (0x28d3afffffffffff, 0xc415f38bc90de13db0b8c15f73, [7, 8, 9, 10, 13, 20, 22, 23, 25, 26, 27, 29, 31, 32, 39, 41, 42, 47, 49, 50, 51, 53, 54, 55])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_21_ok : batch106_21.all check106 = true := by decide

private def batch106_22 : List (Nat × Nat × List Nat) := [
  (0x14ab5fffffffffff, 0xcd5b191fb9862e79881d9c9533, [1, 2, 6, 10, 11, 12, 14, 17, 21, 23, 25, 26, 28, 31, 32, 35, 36, 39, 40, 41, 42, 43, 46, 47, 49, 51, 53, 54]),
  (0x3d0ffffffffffff, 0x56862b21f15c5715c1ecae7a57, [46, 47, 48, 50, 52, 54]),
  (0x22effffffffffff, 0x3f95d5ef4b48e3b4b42151580f, [1, 3, 6, 7, 9, 13, 16, 21, 23, 24, 25, 26, 31, 32, 34, 38, 40, 41, 42, 45, 46, 48, 50, 52, 53]),
  (0x154aaa552aa97545aaad56aab55, 0x7fc01e1ff007fffffff, [14, 16, 23, 25, 40, 42, 45, 47, 49, 51, 54, 56])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_22_ok : batch106_22.all check106 = true := by decide

private def batch106_23 : List (Nat × Nat × List Nat) := [
  (0x165ffffffffffff, 0xd1d94cd1d94cd33591d33591d3, [2, 4, 5, 6, 10, 15, 16, 17, 21, 25, 27, 28, 30, 31, 37, 39, 42, 46, 48]),
  (0xd3ffffffffffff, 0x1621562156215655ee55ee55ee5, [2, 3, 6, 8, 9, 10, 11, 13, 14, 15, 18, 19, 21, 22, 26, 29, 30, 35, 37, 38, 41, 42, 43, 44, 45, 46, 51])
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem batch106_23_ok : batch106_23.all check106 = true := by decide

def cases106 : List (Nat × Nat × List Nat) :=
  batch106_0 ++
  batch106_1 ++
  batch106_2 ++
  batch106_3 ++
  batch106_4 ++
  batch106_5 ++
  batch106_6 ++
  batch106_7 ++
  batch106_8 ++
  batch106_9 ++
  batch106_10 ++
  batch106_11 ++
  batch106_12 ++
  batch106_13 ++
  batch106_14 ++
  batch106_15 ++
  batch106_16 ++
  batch106_17 ++
  batch106_18 ++
  batch106_19 ++
  batch106_20 ++
  batch106_21 ++
  batch106_22 ++
  batch106_23

theorem certificates106 : cases106.all (fun (s,t,ks) =>
    certified 106 (s ^^^ (s &&& t)) (s &&& t) ks) = true := by
  change cases106.all check106 = true
  simp only [cases106, List.all_append,
    batch106_0_ok, batch106_1_ok, batch106_2_ok, batch106_3_ok,
    batch106_4_ok, batch106_5_ok, batch106_6_ok, batch106_7_ok,
    batch106_8_ok, batch106_9_ok, batch106_10_ok, batch106_11_ok,
    batch106_12_ok, batch106_13_ok, batch106_14_ok, batch106_15_ok,
    batch106_16_ok, batch106_17_ok, batch106_18_ok, batch106_19_ok,
    batch106_20_ok, batch106_21_ok, batch106_22_ok, batch106_23_ok, Bool.and_self]

theorem excluded106 (s t : Nat) (ks : List Nat)
    (h : (s,t,ks) ∈ cases106) (x : Bits) :
    ¬Golay.complementary 106 (sparse (s ^^^ (s &&& t)) 0 x)
      (sparse (s &&& t) 106 x) := by
  exact rejection _ _ _ _ (List.all_eq_true.mp certificates106 _ h) x

theorem no_binary_pair106 (s t : Nat) (ks : List Nat)
    (h : (s,t,ks) ∈ cases106) (x y : Golay.Row)
    (hx : Golay.binary 106 x) (hy : Golay.binary 106 y)
    (hs : ∀ i, i<106 → s.testBit i = decide (x i=y i))
    (ht : ∀ i, i<106 → t.testBit i = decide (x i=y (105-i))) :
    ¬Golay.complementary 106 x y :=
  reject_original 106 (by decide) s t ks (List.all_eq_true.mp certificates106 _ h)
    x y hx hy hs ht

#print axioms no_binary_pair106

#print axioms excluded106
end SignParity
