import Std

/-!
Supporting results for the manuscript on ranking arcs by cycle counts.
There is no dependence on the numerical C++ or Python runs in the proofs.
The finite lists checked below are explicit data, not graph-count axioms.
-/

namespace Adam.Loads

/-- An assigned gap contains some of the ordered middle labels.
Keep just the two consecutive labels x,y that can swap. Other labels
come before both or after both. The terminal incidence is Boolean. -/
def terminal (rev : Bool) (hasX hasY : Bool) (later : List Bool)
    (fallback x y : Bool) : Bool :=
  match later.getLast? with
  | some b => b
  | none =>
    if hasX && hasY then (if rev then x else y)
    else if hasX then x else if hasY then y else fallback

def initial (rev : Bool) (hasX hasY : Bool) (earlier : List Bool)
    (fallback x y : Bool) : Bool :=
  match earlier.head? with
  | some b => b
  | none =>
    if hasX && hasY then (if rev then !y else !x)
    else if hasX then !x else if hasY then !y else fallback

def liftBit (b : Bool) : Int := if b then 1 else 0

/-- Terminal tests after deleting the last large part of a gap. -/
theorem endDifference (a b : Bool) (later : List Bool) (f x y : Bool) :
    liftBit (terminal true a b later f x y) -
    liftBit (terminal false a b later f x y) =
    if a && b && later.isEmpty then liftBit x - liftBit y else 0 := by
  cases later with
  | nil => cases a <;> cases b <;> simp [terminal]
  | cons c tail =>
    have h : (c :: tail).getLast? ≠ none := by simp
    unfold terminal
    split <;> simp_all

/-- Initial tests give the same sign as terminal tests. -/
theorem startDifference (a b : Bool) (earlier : List Bool) (f x y : Bool) :
    liftBit (initial true a b earlier f x y) -
    liftBit (initial false a b earlier f x y) =
    if a && b && earlier.isEmpty then liftBit x - liftBit y else 0 := by
  cases earlier with
  | nil => cases a <;> cases b <;> cases x <;> cases y <;> decide +revert
  | cons c tail => simp [initial]

/-- A list of earlier and later labels in each gap. Moving x and y
past one another does not change the number of labels in any gap. -/
def arrange {α : Type} (x y : α) (before after : List α) (a b rev : Bool) :=
  let xs := if a then [x] else []
  let ys := if b then [y] else []
  before ++ (if rev then ys ++ xs else xs ++ ys) ++ after

theorem fullCase {α : Type} (x y : α) (before after : List α) (a b : Bool) :
    (arrange x y before after a b true).Perm
      (arrange x y before after a b false) := by
  cases a <;> cases b <;> simp [arrange]
  apply List.Perm.append_left
  exact List.Perm.swap _ _ _

/-- Integer numerator comparison in the limit at density 1/(d+1).
The two symmetric sums A and B are the terms from omitting one of
each type. Clear denominators before comparing. -/
theorem properSubset (d A B : Nat) (hd : 0 < d) (ha : 0 < A) :
    A + B < (d+1)*(d+1)*A+B := by
  have h : 1 < (d+1)*(d+1) := by
    have p := Nat.mul_le_mul (show 2 ≤ d+1 by omega) (show 2 ≤ d+1 by omega)
    omega
  have z := Nat.mul_lt_mul_of_pos_right h ha
  omega

theorem plusCoefficient (p s d D : Nat) (hi : (d+1)*(s+D) ≤ p) :
    (d+1)*D ≤ p-(d+1)*s := by
  rw [Nat.mul_add] at hi
  omega

theorem minusCoefficient (p s d : Nat) (hd : 1 ≤ d) (hp : 0 < p) :
    s < p+d*s := by
  have h := Nat.mul_le_mul_right s hd
  omega

/-- A strict comparison of a collection of terminal arc counts survives
every system of nonnegative integer multipliers with some positive entry. -/
def weighted (xs : List (Nat × Nat × Nat)) : Nat × Nat :=
  xs.foldr (fun x z => (x.1*x.2.1+z.1, x.1*x.2.2+z.2)) (0,0)

theorem weightedComparison (xs : List (Nat × Nat × Nat))
    (h : ∀ e ∈ xs, e.2.1 < e.2.2) :
    (weighted xs).1 ≤ (weighted xs).2 ∧
    ((∃ e ∈ xs, 0 < e.1) → (weighted xs).1 < (weighted xs).2) := by
  induction xs with
  | nil => simp [weighted]
  | cons a l ih =>
    have p := h a (by simp)
    specialize ih (fun e he => h e (List.mem_cons_of_mem a he))
    have q := Nat.mul_le_mul_left a.1 (Nat.le_of_lt p)
    simp only [weighted, List.foldr_cons] at ih ⊢
    constructor
    · omega
    rintro ⟨e, he, hp⟩
    rcases List.mem_cons.mp he with x | y
    · subst e
      have f := Nat.mul_lt_mul_of_pos_left p hp
      omega
    · have hh := ih.2 ⟨e,y,hp⟩
      omega

/-- For a list in increasing order of length, take all suffix sums. -/
def upper : List Nat → List Nat
  | [] => []
  | x :: xs => (x + xs.sum) :: upper xs

theorem suffixAt (v : List Nat) (i : Nat) (h : i < v.length) :
    (upper v)[i]? = some (v.drop i).sum := by
  induction v generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero => simp [upper]
    | succ j =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at h
      simpa [upper] using ih j h

def below : List Nat → List Nat → Bool
  | [], [] => true
  | x::xs, y::ys => decide (x < y) && below xs ys
  | _, _ => false

theorem belowAt (a b : List Nat) (h : below a b = true) (i : Nat)
    (p : i < a.length) :
    ∃ x y, a[i]? = some x ∧ b[i]? = some y ∧ x < y := by
  induction a generalizing b i with
  | nil => simp at p
  | cons x xs ih =>
    cases b with
    | nil => simp [below] at h
    | cons y ys =>
      simp [below] at h
      cases i with
      | zero => exact ⟨x,y,rfl,rfl,h.1⟩
      | succ i => exact ih ys h.2 i (by simpa using p)

/-- Only the arithmetic of the displayed integer data is certified here.
Entry j records the value at length j+3. The rival vector takes the
largest loss among other games separately at each cutoff. -/
def lostPlus : List Nat := [
  2, 77, 1544,
  22957, 324428, 4570137,
  63245142, 844684407, 10785995055,
  131254951932, 1521460799424, 16804181579364,
  176863451898276, 1773330730648164, 16926307737681528,
  153645184305905940, 1324789462059096276, 10836521643090909042,
  83977400901783180528, 615667007568681591246, 4263573542878951993602,
  27842606675158442219622, 171129007645414039728396, 987788314602579270519234,
  5341118773715146779734142, 26974535059087184040133932, 126807436733570810379800280,
  552674999503155978254744244, 2222758905821946904039069896, 8203609804899619144527735204,
  27601826251371765674486987088, 83990610336779256848727343212, 228903008321422957822698547143,
  551984810857505255608002842607, 1159659974553519751187239823454, 2079749502325797762862380761721,
  3096203945434003903993049711682, 3674058463016211156798115271097, 3258470476060258930847343934686,
  1920242954442659175093363600303, 564033579307843605674065382943]

def madePlus : List Nat := [
  1, 18, 1003,
  17717, 256746, 3628233,
  50545800, 685515393, 8945861157,
  111596850684, 1326603842604, 15004704206232,
  161325548109108, 1647502265811312, 15968209097847888,
  146772014068122444, 1278273111535906758, 10539371144050140582,
  82186657818254861994, 605504547177524113284, 4209438304970770541454,
  27573223180135725528120, 169885470786342927283296, 982516251029523184812942,
  5320907279915553616768362, 26906331658367227083461316, 126616049442030226662795024,
  552299534344164816677069676, 2222755071009946170801199200, 8208144024352920591785254764,
  27629620400309213106255902616, 84106465243605072126939947652, 229288624418487874272752720655,
  553052643276104283490252958925, 1162140099607904207540123567268, 2084542932212608458008759226543,
  3103756608349340490803476143168, 3683417920015498584762533051907, 3267051516074713653653167275840,
  1925429395898897016771484238913, 565586262672928769845923790329]

def rivalPlus : List Nat := [
  9230844040287538889225549115351, 9230844040287538889225549115336, 9230844040287538889225549115082,
  9230844040287538889225549111271, 9230844040287538889225549053009, 9230844040287538889225548160255,
  9230844040287538889225534973725, 9230844040287538889225349521522, 9230844040287538889222862077236,
  9230844040287538889190941858172, 9230844040287538888798876624324, 9230844040287538884199690261748,
  9230844040287538832847782100634, 9230844040287538288953204005898, 9230844040287532839324897128396,
  9230844040287481284777007979649, 9230844040287021391545443917517, 9230844040283156187493332439496,
  9230844040252568484997441697150, 9230844040024780081838541479276, 9230844038429514827635500138865,
  9230844027932513962286858249585, 9230843963111279759362896228126, 9230843588028928772857522018884,
  9230841558202688103071811608604, 9230831309053445246861583175344, 9230783161636755708885342233748,
  9230573445772257290225268246636, 9229729917068291320775138925504, 9226611842751271995302355387264,
  9216080054462021476824892287036, 9183797419076244708708618126279, 9094735610723146505704298442684,
  8875822243755895184582523943632, 8402409381164489389345016641941, 7516005052663048512160782700875,
  6108931746870331264329182216472, 4268904568989270312611116015938, 2367298197538696111760749264509,
  912538653004168374354772281516, 181059267776712148420182877266]

def totalPlus : Nat := 90092196488810397407156313450941

def afterPlus : Nat := 90133303294339293748513515657912

def lostMinus : List Nat := [
  2, 57, 1394,
  21787, 312898, 4440987,
  61850952, 833531247, 10770417225,
  132851703312, 1561357332864, 17467708665924,
  185895543630996, 1880585787852144, 18070448588581608,
  164790232506647820, 1424940284676787416, 11672361168478676172,
  90485410723508159928, 663080169971919021246, 4587317754850270121202,
  29915789377945896038052, 183577189998459494338956, 1057801064701866537630474,
  5709353044233364592494122, 28781456124235227519443292, 135055105950120114449063520,
  587565504123126934463033364, 2358945519498196323646647456, 8691455065787164760682330324,
  29195270195033888672040735048, 88699079920870885554985614732, 241368481256200890312370101183,
  581197543225629656818260630267, 1219330237287929869898458227864, 2183843304571800821286731799681,
  3247017503563909216254478398192, 3848306332735082726257225778757, 3409013402747900136270092145636,
  2006708227842973725263884816143, 588798745842878329477118203233]

def madeMinus : List Nat := [
  1, 38, 1173,
  18667, 262486, 3670083,
  50924700, 686943153, 8886254517,
  109597599504, 1286719107084, 14379250185072,
  152967280373748, 1548714530956212, 14913732375730008,
  136472057534705364, 1185389163815205258, 9761301465877717992,
  76106504694377812194, 561056871235054781304, 3904976571259758299334,
  25617784864930423825050, 158112430488418497921036, 916135252139926916849862,
  4970969582738336716441482, 25185535613653555306405476, 118746020908776350080709424,
  518945757202197507253187916, 2092345715743534727743487040, 7740255715413454752584883084,
  26099108645701207176213038136, 79577722267909984900458445572, 217283498614779705022232422575,
  524884671535082747768324088885, 1104538416256144639942229985228, 1983950110268741827379094347943,
  2957868175187974592440543070808, 3514699727758279883494760821947, 3121154539697446923426219819000,
  1841560981583643089282141944713, 541545425544294629020740627009]

def rivalMinus : List Nat := [
  9257123259999569379031111426930, 9257123259999569379031111426915, 9257123259999569379031111426640,
  9257123259999569379031111422431, 9257123259999569379031111358637, 9257123259999569379031110392308,
  9257123259999569379031096221828, 9257123259999569379030897766808, 9257123259999569379028245046339,
  9257123259999569378994339285108, 9257123259999569378579903863888, 9257123259999569373744821325680,
  9257123259999569320062897865878, 9257123259999568754572681706262, 9257123259999563116741608564488,
  9257123259999510017101769982129, 9257123259999038155969481831429, 9257123259995085394340066734268,
  9257123259963892285776793366008, 9257123259732147284871342607022, 9257123258112450852907678509863,
  9257123247473044357554302962703, 9257123181869318002634275584456, 9257122802741051691530756231400,
  9257120753274114033280849140114, 9257110414852172290716735451620, 9257061888727705673307723529584,
  9256850679124781487175316964444, 9256001696442922270561236267336, 9252865283062479317609056241508,
  9242277049598994631299994640352, 9209836531672970900681498147343, 9120376844132926915297190117925,
  8900569502531511199893067355397, 8425388872915197765552117392220, 7535958160127860763457581871243,
  6124494227906638226364113334582, 4279223763160664324340838549239, 2372674427470544615801742051108,
  914469878486917813412369018538, 181414197315355587940700234073]

def totalMinus : Nat := 90811325550002319961818866283101

def afterMinus : Nat := 89279702563652543896855353925702

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- Relate the monotone weights to their first differences.
The parameter u is the running weight carried into the next slot. -/
def byLength (u : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (step,x) :: xs => (u+step)*x + byLength (u+step) xs

def byCutoff : List (Nat × Nat) → Nat
  | [] => 0
  | (step,x) :: xs => step * (x + (xs.map Prod.snd).sum) + byCutoff xs

theorem transform (u : Nat) (xs : List (Nat × Nat)) :
    byLength u xs = u * (xs.map Prod.snd).sum + byCutoff xs := by
  induction xs generalizing u with
  | nil => simp [byLength, byCutoff]
  | cons y xs ih =>
    obtain ⟨step,x⟩ := y
    rw [byLength, byCutoff, ih (u+step)]
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
    omega

def labels := List.range 43
def wins (rows : List Nat) (i j : Nat) : Bool :=
  (rows[i]?.getD 0).testBit j

def checkRows (rows : List Nat) : Bool :=
  rows.length == 43 && labels.all fun i =>
    !(wins rows i i) && labels.all fun j =>
      (i == j) || (wins rows i j != wins rows j i)

def scores (rows : List Nat) : List Nat :=
  labels.map fun i => labels.countP (wins rows i)

def triangle (rows : List Nat) (i j : Nat) : Nat :=
  labels.countP fun k => wins rows j k && wins rows k i

def rowsPlus : List Nat := [
  8796076244998, 8796076245016, 5450537983570, 16777205,
  16777185, 8796082626119, 8796089007235, 8796084992295,
  8796076962407, 8796077679811, 8796079114627, 8796081984259,
  8796087723523, 8796082424871, 8796088604739, 8796084187303,
  8796092129603, 8796091237031, 8796089451879, 8796085881575,
  8796078740967, 8796081236931, 8796086228867, 8796079435559,
  5450514825240, 2104953405468, 4209906810904, 8419813621784,
  8043550998556, 7291025752092, 5785975259164, 2775874273308,
  5551748546584, 2307420848156, 4614841696280, 433607147548,
  867214295064, 1734428590104, 3468857180184, 6937714360344,
  5079352475676, 1362628706332, 2725257412632]

def rowsMinus : List Nat := [
  8796076244998, 8796076245016, 16777202, 5450537983573,
  16777185, 8796082626123, 8796089007235, 8796084992299,
  8796076962411, 8796077679811, 8796079114627, 8796081984259,
  8796087723523, 8796082424875, 8796088604739, 8796084187307,
  8796092129603, 8796091237035, 8796089451883, 8796085881579,
  8796078740971, 8796081236931, 8796086228867, 8796079435563,
  5450514825236, 2104953405468, 4209906810900, 8419813621780,
  8043550998556, 7291025752092, 5785975259164, 2775874273308,
  5551748546580, 2307420848156, 4614841696276, 433607147548,
  867214295060, 1734428590100, 3468857180180, 6937714360340,
  5079352475676, 1362628706332, 2725257412628]

theorem rowFacts :
    checkRows rowsPlus = true ∧ checkRows rowsMinus = true ∧
    scores rowsPlus = scores rowsMinus ∧
    rowsPlus.take 2 = rowsMinus.take 2 ∧
    wins rowsPlus 0 1 = true ∧ wins rowsMinus 0 1 = true ∧
    triangle rowsPlus 0 1 = 2 ∧ triangle rowsMinus 0 1 = 2 ∧
    triangle rowsPlus 1 0 = 1 ∧ triangle rowsMinus 1 0 = 1 := by
  decide +kernel

theorem firstTournament :
    lostPlus.length = 41 ∧ madePlus.length = 41 ∧
    below (madePlus.take 29) (lostPlus.take 29) = true ∧
    below (lostPlus.drop 29) (madePlus.drop 29) = true ∧
    below (upper lostPlus) (upper madePlus) = true ∧
    below rivalPlus (upper lostPlus) = true ∧
    totalPlus + madePlus.sum = afterPlus + lostPlus.sum ∧
    totalPlus < afterPlus := by
  decide +kernel

theorem secondTournament :
    lostMinus.length = 41 ∧ madeMinus.length = 41 ∧
    below madeMinus lostMinus = true ∧
    below (upper madeMinus) (upper lostMinus) = true ∧
    below rivalMinus (upper lostMinus) = true ∧
    totalMinus + madeMinus.sum = afterMinus + lostMinus.sum ∧
    afterMinus < totalMinus := by
  decide +kernel

#print axioms endDifference
#print axioms startDifference
#print axioms fullCase
#print axioms properSubset
#print axioms plusCoefficient
#print axioms minusCoefficient
#print axioms weightedComparison
#print axioms transform
#print axioms rowFacts
#print axioms suffixAt
#print axioms belowAt
#print axioms firstTournament
#print axioms secondTournament

end Adam.Loads
