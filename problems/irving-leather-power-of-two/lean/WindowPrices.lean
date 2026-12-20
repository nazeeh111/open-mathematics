import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Data.Nat.Basic

/-!
Bounds for all ordered lists of sixteen line lengths at each event
count. An entry is the number of missing designations on that line.
The endpoint estimates use one-dimensional potentials checked at all
pairs of nonnegative arguments with sum at most the number of holes.
-/
namespace IrvingLeather.WindowPrices
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def general : ℕ → ℕ
  | 0 => 191
  | 1 => 170
  | 2 => 149
  | 3 => 128
  | 4 => 108
  | 5 => 86
  | 6 => 68
  | 7 => 44
  | 8 => 28
  | _ => 0
def swaps : ℕ → ℕ
  | 0 => 190
  | 1 => 170
  | 2 => 148
  | 3 => 128
  | 4 => 107
  | 5 => 86
  | 6 => 66
  | 7 => 44
  | 8 => 28
  | _ => 0
def old : ℕ → ℕ
  | 0 => 200
  | 1 => 176
  | 2 => 156
  | 3 => 132
  | 4 => 112
  | 5 => 88
  | 6 => 72
  | 7 => 44
  | 8 => 28
  | _ => 0

def fee (h price : ℕ → ℕ) (clip b : ℕ) := price b + clip * (old b - h b)

abbrev test (cap : ℕ) (h f a p : ℕ → ℕ) :=
  a 0 = 0 ∧ p 0 = 0 ∧
  ∀ i j : Fin (cap+1), i.val + j.val ≤ cap →
    a (i.val+j.val) + h i.val ≤ a j.val + h 0 ∧
    f 0 + p (i.val+j.val) ≤ f i.val + p j.val

theorem lists {cap : ℕ} {h f a p : ℕ → ℕ} (t : test cap h f a p)
    (l : List ℕ) (b : l.sum ≤ cap) :
    a l.sum + (l.map h).sum ≤ l.length*h 0 ∧
    l.length*f 0 + p l.sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp [t.1,t.2.1]
  | cons i l ih =>
    rw [List.sum_cons] at b
    obtain ⟨u,v⟩ := t.2.2 ⟨i,by omega⟩ ⟨l.sum,by omega⟩ b
    change a (i+l.sum) + h i ≤ a l.sum + h 0 at u
    change f 0 + p (i+l.sum) ≤ f i + p l.sum at v
    obtain ⟨ih1,ih2⟩ := ih (by omega)
    simp only [List.sum_cons,List.map_cons,List.length_cons,Nat.succ_mul]
    constructor <;> omega

-- Histogram prices for q117 up to the relevant number of holes.
def unit117 : ℕ → ℕ
  | 0 => 0
  | 1 => 1248547267327531008
  | 2 => 1515366644032241408
  | 3 => 2762142349190119936
  | 4 => 3024655990210832896
  | 5 => 4269767202472671232
  | 6 => 3311380496343730176
  | 7 => 5785133846504916992
  | 8 => 4816117767358060544
  | 9 => 7252943554242526208
  | 10 => 6245503134067905536
  | _ => 0
def f117 (h : ℕ → ℕ) := fee h unit117 307160534474836864

-- Histogram prices for q118 up to the relevant number of holes.
def unit118 : ℕ → ℕ
  | 0 => 0
  | 1 => 1258041819792624640
  | 2 => 1512070265069968384
  | 3 => 2768474522585877504
  | 4 => 3017759238892240384
  | _ => 0
def f118 (h : ℕ → ℕ) := fee h unit118 307461465891493632

-- Histogram prices for q119 up to the relevant number of holes.
def unit119 : ℕ → ℕ
  | 0 => 0
  | 1 => 1390756608568815872
  | 2 => 1512743838422066688
  | _ => 0
def f119 (h : ℕ → ℕ) := fee h unit119 325152291782331264

-- Histogram prices for q120 up to the relevant number of holes.
def unit120 : ℕ → ℕ
  | 0 => 0
  | _ => 0
def f120 (h : ℕ → ℕ) := fee h unit120 319397894735562944

def a115 : ℕ → ℕ
  | 0 => 0
  | 1 => 21
  | 2 => 42
  | 3 => 63
  | 4 => 83
  | 5 => 104
  | 6 => 123
  | 7 => 144
  | 8 => 163
  | 9 => 184
  | 10 => 191
  | _ => 0
def p115 : ℕ → ℕ
  | 0 => 0
  | 1 => 327065663903020416
  | 2 => 654131327806040832
  | 3 => 981196991709061248
  | 4 => 1308262655612081664
  | 5 => 1635328319515102080
  | 6 => 1775577823969545856
  | 7 => 2102643487872566272
  | 8 => 2051672957084528768
  | 9 => 2378738620987549184
  | 10 => 2705804284890569600
  | _ => 0

theorem check115 : test 10 general (f117 general) a115 p115 := by
  decide

theorem bound115 (l : List ℕ) (n : l.length = 16) (b : l.sum = 10) :
    (l.map general).sum ≤ 2865 ∧
    46936921249267078016 ≤ (l.map (f117 general)).sum := by
  obtain ⟨u,v⟩ := lists check115 l (by omega)
  rw [b,n] at u v
  change 191 + (l.map general).sum ≤ 3056 at u
  change 46936921249267078016 ≤ (l.map (f117 general)).sum at v
  exact ⟨by omega,v⟩

theorem bound116 (l : List ℕ) (n : l.length = 16) (b : l.sum = 8) :
    (l.map general).sum ≤ 2893 ∧
    46282789921461037184 ≤ (l.map (f117 general)).sum := by
  obtain ⟨u,v⟩ := lists check115 l (by omega)
  rw [b,n] at u v
  change 163 + (l.map general).sum ≤ 3056 at u
  change 46282789921461037184 ≤ (l.map (f117 general)).sum at v
  exact ⟨by omega,v⟩

theorem bound117 (l : List ℕ) (n : l.length = 16) (b : l.sum = 6) :
    (l.map general).sum ≤ 2933 ∧
    46006694788346054272 ≤ (l.map (f117 general)).sum := by
  obtain ⟨u,v⟩ := lists check115 l (by omega)
  rw [b,n] at u v
  change 123 + (l.map general).sum ≤ 3056 at u
  change 46006694788346054272 ≤ (l.map (f117 general)).sum at v
  exact ⟨by omega,v⟩

def a118 : ℕ → ℕ
  | 0 => 0
  | 1 => 21
  | 2 => 42
  | 3 => 63
  | 4 => 83
  | _ => 0
def p118 : ℕ → ℕ
  | 0 => 0
  | 1 => 335657422118143744
  | 2 => 671314844236287488
  | 3 => 1006972266354431232
  | 4 => 1342629688472574976
  | _ => 0

theorem check118 : test 4 general (f118 general) a118 p118 := by
  decide

theorem bound118 (l : List ℕ) (n : l.length = 16) (b : l.sum = 4) :
    (l.map general).sum ≤ 2973 ∧
    45617080776847657984 ≤ (l.map (f118 general)).sum := by
  obtain ⟨u,v⟩ := lists check118 l (by omega)
  rw [b,n] at u v
  change 83 + (l.map general).sum ≤ 3056 at u
  change 45617080776847657984 ≤ (l.map (f118 general)).sum at v
  exact ⟨by omega,v⟩

def a119 : ℕ → ℕ
  | 0 => 0
  | 1 => 21
  | 2 => 42
  | _ => 0
def p119 : ℕ → ℕ
  | 0 => 0
  | 1 => 415299733221822080
  | 2 => 830599466443644160
  | _ => 0

theorem check119 : test 2 general (f119 general) a119 p119 := by
  decide

theorem bound119 (l : List ℕ) (n : l.length = 16) (b : l.sum = 2) :
    (l.map general).sum ≤ 3014 ∧
    47652529483099346176 ≤ (l.map (f119 general)).sum := by
  obtain ⟨u,v⟩ := lists check119 l (by omega)
  rw [b,n] at u v
  change 42 + (l.map general).sum ≤ 3056 at u
  change 47652529483099346176 ≤ (l.map (f119 general)).sum at v
  exact ⟨by omega,v⟩

def a119s : ℕ → ℕ
  | 0 => 0
  | 1 => 20
  | 2 => 40
  | _ => 0
def p119s : ℕ → ℕ
  | 0 => 0
  | 1 => 90147441439490816
  | 2 => 180294882878981632
  | _ => 0

theorem check119s : test 2 swaps (f119 swaps) a119s p119s := by
  decide

theorem bound119s (l : List ℕ) (n : l.length = 16) (b : l.sum = 2) :
    (l.map swaps).sum ≤ 3000 ∧
    52204661568051983872 ≤ (l.map (f119 swaps)).sum := by
  obtain ⟨u,v⟩ := lists check119s l (by omega)
  rw [b,n] at u v
  change 40 + (l.map swaps).sum ≤ 3040 at u
  change 52204661568051983872 ≤ (l.map (f119 swaps)).sum at v
  exact ⟨by omega,v⟩

def a120s : ℕ → ℕ
  | 0 => 0
  | _ => 0
def p120s : ℕ → ℕ
  | 0 => 0
  | _ => 0

theorem check120s : test 0 swaps (f120 swaps) a120s p120s := by
  decide

theorem bound120s (l : List ℕ) (n : l.length = 16) (b : l.sum = 0) :
    (l.map swaps).sum ≤ 3040 ∧
    51103663157690071040 ≤ (l.map (f120 swaps)).sum := by
  obtain ⟨u,v⟩ := lists check120s l (by omega)
  rw [b,n] at u v
  change 0 + (l.map swaps).sum ≤ 3040 at u
  change 51103663157690071040 ≤ (l.map (f120 swaps)).sum at v
  exact ⟨by omega,v⟩

#print axioms lists
#print axioms bound115
#print axioms bound116
#print axioms bound117
#print axioms bound118
#print axioms bound119
#print axioms bound119s
#print axioms bound120s
end IrvingLeather.WindowPrices
