import SignParity

/-! Degree-two sign certificates.  The variables are indexed by original
positions. Distinct sparse supports permit one sign bit per position. -/
namespace QuadraticSigns
open SignParity
abbrev E := Nat × Nat
abbrev Assignment := Nat → Bool

private theorem xor4 (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem sum_xor (x : Bits) (a b N : Nat) :
    dot x (a ^^^ b) N = ((dot x a N) ^^ (dot x b N)) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [dot,ih,Nat.testBit_xor]
    rw [←xor4]
    cases a.testBit N <;> cases b.testBit N <;> cases x N <;> rfl

private theorem sum_zero (x : Bits) (N : Nat) : dot x 0 N = false := by
  induction N with
  | zero => rfl
  | succ N ih => simp [dot,ih]

private theorem sum_atom (x : Bits) (i N : Nat) :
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

def mon (n i j : Nat) : Nat := 2^(n * min i j + max i j)
def unit (n : Nat) : Nat := 2^(n*n)
def value (n : Nat) (x : Assignment) (bits : Nat) : Bool :=
  dot (fun r => if r=n*n then true else x (r/n) && x (r%n)) bits (n*n+1)

private theorem val_xor (n : Nat) (x : Assignment) (a b : Nat) :
    value n x (a ^^^ b) = (value n x a ^^ value n x b) := sum_xor _ _ _ _
private theorem val_zero (n : Nat) (x : Assignment) : value n x 0 = false := sum_zero _ _
private theorem val_unit (n : Nat) (x : Assignment) : value n x (unit n) = true := by
  simp [value,unit,sum_atom]
private theorem val_mon (n : Nat) (x : Assignment) (i j : Nat) (hi : i<n) (hj : j<n) :
    value n x (mon n i j) = (x i && x j) := by
  have hm : max i j < n := Nat.max_lt.mpr ⟨hi,hj⟩
  have hmin : min i j + 1 ≤ n := by omega
  have h : n*min i j + max i j < n*n := calc
    _ < n*min i j + n := Nat.add_lt_add_left hm _
    _ = n*(min i j+1) := by simp [Nat.mul_succ]
    _ ≤ n*n := Nat.mul_le_mul_left n hmin
  simp only [value,mon,sum_atom,if_pos (show n*min i j+max i j<n*n+1 by omega),
    if_neg (Nat.ne_of_lt h),Nat.mul_add_div (show n>0 by omega),
    Nat.div_eq_of_lt hm,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hm]
  by_cases hij : i≤j
  · simp [Nat.min_eq_left hij,Nat.max_eq_right hij]
  · have hji : j≤i := by omega
    simp [Nat.min_eq_right hji,Nat.max_eq_left hji,Bool.and_comm]

private def edgeVal (x : Assignment) (e : E) : Bool := x e.1 ^^ x e.2
private def num (x : Assignment) : List E → Nat
  | [] => 0
  | e::es => (if edgeVal x e then 1 else 0) + num x es

/-- Natural multiplier n denotes the constant 1; j<n denotes sign bit j. -/
def timesVar (n i j : Nat) := if j=n then mon n i i else mon n i j
private def varVal (n : Nat) (x : Assignment) (j : Nat) := if j=n then true else x j
private theorem timesVar_ok (n : Nat) (x : Assignment) (i j : Nat) (hi : i<n) (hj : j≤n) :
    value n x (timesVar n i j) = (x i && varVal n x j) := by
  by_cases h : j=n
  · simp [timesVar,varVal,h,val_mon _ _ _ _ hi hi]
  · simp [timesVar,varVal,h,val_mon _ _ _ _ hi (show j<n by omega)]

private def timesEdge (n : Nat) (e : E) (j : Nat) :=
  timesVar n e.1 j ^^^ timesVar n e.2 j
private def bounds (n : Nat) (e : E) := e.1<n ∧ e.2<n
private theorem timesEdge_ok (n : Nat) (x : Assignment) (e : E) (j : Nat)
    (he : bounds n e) (hj : j≤n) :
    value n x (timesEdge n e j) = (edgeVal x e && varVal n x j) := by
  rw [timesEdge,val_xor,timesVar_ok _ _ _ _ he.1 hj,timesVar_ok _ _ _ _ he.2 hj]
  unfold edgeVal
  cases x e.1 <;> cases x e.2 <;> cases varVal n x j <;> rfl

def lin (n j : Nat) : List E → Nat
  | [] => 0
  | e::es => timesEdge n e j ^^^ lin n j es

private theorem step1 (b : Bool) (q : Nat) :
    (b ^^ decide (q%2=1)) = decide (((if b then 1 else 0)+q)%2=1) := by
  cases b <;> by_cases h : q%2=1 <;> simp [h] <;> omega

private theorem lin_ok (n : Nat) (x : Assignment) (es : List E) (j : Nat)
    (hb : ∀ e ∈ es, bounds n e) (hj : j≤n) :
    value n x (lin n j es) = (decide (num x es%2=1) && varVal n x j) := by
  induction es with
  | nil => simp [lin,val_zero,num]
  | cons e es ih =>
    rw [lin,val_xor,timesEdge_ok _ _ _ _ (hb _ (by simp)) hj,
      ih (fun f hf => hb f (by simp [hf]))]
    rw [num,←step1]
    cases edgeVal x e <;> cases decide (num x es%2=1) <;> cases varVal n x j <;> rfl

private def bil (n : Nat) (e : E) (es : List E) :=
  lin n e.1 es ^^^ lin n e.2 es

def quad (n : Nat) : List E → Nat
  | [] => 0
  | e::es => bil n e es ^^^ quad n es

private theorem step2 (b : Bool) (q : Nat) :
    ((decide (q%2=1) && b) ^^ decide (q/2%2=1)) =
      decide (((if b then 1 else 0)+q)/2%2=1) := by
  cases b <;> by_cases h : q%2=1 <;> by_cases h' : q/2%2=1 <;> simp [h,h'] <;> omega

private theorem quad_ok (n : Nat) (x : Assignment) (es : List E)
    (hb : ∀ e ∈ es, bounds n e) :
    value n x (quad n es) = decide (num x es/2%2=1) := by
  induction es with
  | nil => simp [quad,val_zero,num]
  | cons e es ih =>
    have he := hb e (by simp)
    have hs : ∀ f ∈ es, bounds n f := fun f hf => hb f (by simp [hf])
    rw [quad,bil,val_xor,val_xor,lin_ok _ _ _ _ hs (Nat.le_of_lt he.1),
      lin_ok _ _ _ _ hs (Nat.le_of_lt he.2), ih hs, num,←step2]
    simp only [varVal,if_neg (Nat.ne_of_lt he.1),if_neg (Nat.ne_of_lt he.2),edgeVal]
    cases x e.1 <;> cases x e.2 <;> cases decide (num x es%2=1) <;> rfl


def lagEdges (n u v k : Nat) : List E :=
  edges u 0 k (List.range (n-k)) ++ edges v 0 k (List.range (n-k))

private theorem edges_ok (m k n : Nat) (is' : List Nat) (hi : ∀ i ∈ is', i<n-k) :
    ∀ e ∈ edges m 0 k is', bounds n e := by
  intro e he
  simp [edges] at he
  obtain ⟨i,him,_,rfl⟩ := he
  have h := hi i him
  dsimp [bounds]
  omega

private theorem lag_bounds (n u v k : Nat) : ∀ e ∈ lagEdges n u v k, bounds n e := by
  intro e he
  rcases List.mem_append.mp he with ha | hb
  · exact edges_ok _ _ _ _ (fun _ => List.mem_range.mp) _ ha
  · exact edges_ok _ _ _ _ (fun _ => List.mem_range.mp) _ hb

private theorem count_balance' (x : Assignment) (es : List E) :
    balance x es = (es.length : Int) - 2*(num x es : Int) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨i,j⟩
    simp only [balance,num,edgeVal,List.length_cons,ih]
    have digit (a b : Bool) (l z : Nat) :
        sign a * sign b + (l - 2*(z:Int)) =
          ((l+1:Nat):Int) - 2*((((if a ^^ b then 1 else 0)+z):Nat):Int) := by
      cases a <;> cases b <;> simp [sign] <;> omega
    exact digit _ _ _ _

private theorem balance_edge (m k : Nat) (is' : List Nat) (x : Bits) :
    balance x (edges m 0 k is') =
      (is'.map fun i => sparse m 0 x i * sparse m 0 x (i+k)).sum := by
  induction is' with
  | nil => rfl
  | cons i is' ih =>
    cases h1 : m.testBit i <;> cases h2 : m.testBit (i+k) <;>
      simp [edges,sparse,h1,h2,balance] at ih ⊢ <;> omega

private theorem cat_balance (x : Bits) (es fs : List E) :
    balance x (es ++ fs) = balance x es + balance x fs := by
  induction es with
  | nil => simp [balance]
  | cons e es ih =>
    rcases e with ⟨i,j⟩
    simp [balance,ih,Int.add_assoc]

private theorem target_count (n u v k : Nat) (x : Bits) (hk : 0<k ∧ k<n)
    (hc : Golay.complementary n (sparse u 0 x) (sparse v 0 x)) :
    num x (lagEdges n u v k) = (lagEdges n u v k).length/2 := by
  have hh : balance x (lagEdges n u v k) = 0 := by
    rw [lagEdges,cat_balance,balance_edge,balance_edge]
    exact hc k hk.1 hk.2
  rw [count_balance'] at hh
  omega

/-- none selects the second bit; some n selects the unmultiplied parity;
some j, j<n, selects the parity times sign bit j. -/
abbrev Term := Nat × Option Nat

def poly (n u v : Nat) (t : Term) : Nat :=
  let es := lagEdges n u v t.1
  let target := es.length/2
  match t.2 with
  | none => quad n es ^^^ (if target/2%2=1 then unit n else 0)
  | some j => lin n j es ^^^ (if target%2=1 then
        (if j=n then unit n else mon n j j) else 0)

def allowed (n : Nat) (t : Term) : Bool :=
  decide (0<t.1 ∧ t.1<n) && (match t.2 with | none => true | some j => decide (j≤n))

private theorem poly_ok (n u v : Nat) (t : Term) (x : Bits) (ok : allowed n t = true)
    (hc : Golay.complementary n (sparse u 0 x) (sparse v 0 x)) :
    value n x (poly n u v t) = false := by
  rcases t with ⟨k,_|j⟩
  · simp [allowed] at ok
    have h := target_count _ _ _ _ x ok hc
    simp only [poly,val_xor,quad_ok _ _ _ (lag_bounds n u v k),h]
    split <;> simp_all [val_zero,val_unit]
  · simp [allowed] at ok
    have h := target_count _ _ _ _ x ok.1 hc
    simp only [poly,val_xor,lin_ok _ _ _ _ (lag_bounds n u v k) ok.2,h]
    by_cases hj : j=n
    · subst j
      split <;> simp_all [val_unit,val_zero,varVal]
    · have hj' : j<n := by omega
      split <;> simp_all [val_mon _ _ _ _ hj' hj', val_zero,varVal]

def sumPolys (n u v : Nat) : List Term → Nat
  | [] => 0
  | t::ts => poly n u v t ^^^ sumPolys n u v ts

def certified (n u v : Nat) (terms : List Term) : Bool :=
  terms.all (allowed n) && decide (sumPolys n u v terms = unit n)

theorem rejection (n u v : Nat) (terms : List Term)
    (cert : certified n u v terms = true) (x : Bits) :
    ¬Golay.complementary n (sparse u 0 x) (sparse v 0 x) := by
  intro hc
  simp only [certified,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at cert
  have aux (ts : List Term) (h : ∀ t ∈ ts, allowed n t=true) :
      value n x (sumPolys n u v ts) = false := by
    induction ts with
    | nil => exact val_zero ..
    | cons t ts ih =>
      rw [sumPolys,val_xor,poly_ok _ _ _ _ _ (h _ (by simp)) hc,
        ih (fun _ hm => h _ (by simp [hm]))]; rfl
  have bad := aux terms cert.1
  rw [cert.2,val_unit] at bad
  contradiction


private theorem corr_agree (n k : Nat) (f g : Golay.Row) (h : ∀ i, i<n → f i=g i) :
    Golay.corr n k f = Golay.corr n k g := by
  unfold Golay.corr
  congr 1
  apply List.map_congr_left
  intro i hi
  have hb := List.mem_range.mp hi
  rw [h i (by omega),h (i+k) (by omega)]

private theorem lookup (a b c d : Int)
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1)
    (hm : a=b ↔ c≠d) :
    let p := (a+b)/2
    let r := (c-d)/2
    let u := (p+r)/2
    let v := (p-r)/2
    let s := decide (a=b)
    let t := decide (a=d)
    let bit := if s && t then decide (v = -1) else decide (u = -1)
    (if s ^^ (s && t) then sign bit else 0) = u ∧
    (if s && t then sign bit else 0) = v := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> first | decide | simp_all

/-- A checked degree-two certificate excludes every binary candidate whose
two agreement masks are s,t, with no affine sign parametrization assumed. -/
private theorem transfer (n : Nat) (hn : 1<n) (s t : Nat)
    (bad : ∀ bits, ¬Golay.complementary n (sparse (s ^^^ (s &&& t)) 0 bits)
      (sparse (s &&& t) 0 bits)) (x y : Golay.Row)
    (hx : Golay.binary n x) (hy : Golay.binary n y)
    (hs : ∀ i, i<n → s.testBit i = decide (x i=y i))
    (ht : ∀ i, i<n → t.testBit i = decide (x i=y (n-1-i))) :
    ¬Golay.complementary n x y := by
  intro comp
  let u := FromGolay.Urow n x y
  let v := FromGolay.Vrow n x y
  let bits : Bits := fun i => if (s &&& t).testBit i then decide (v i = -1) else decide (u i = -1)
  have hh (i : Nat) (hi : i<n) :
      sparse (s ^^^ (s &&& t)) 0 bits i = u i ∧ sparse (s &&& t) 0 bits i = v i := by
    have j : n-1-i<n := by omega
    have hi' : i ≤ n-1 := by omega
    have z := lookup (x i) (y i) (x (n-1-i)) (y (n-1-i))
      (hx i hi) (hy i hi) (hx _ j) (hy _ j) (Golay.mirror_agreement n hn x y hx hy comp i hi)
    simp only [sparse,bits,Nat.zero_add,Nat.testBit_xor,Nat.testBit_and,hs i hi,ht i hi]
    simpa only [u,v,FromGolay.Urow,FromGolay.Vrow,FromGolay.leftHalf,FromGolay.rightHalf,
      FromGolay.reflect,GolaySelector.intReverse,if_pos hi,if_pos hi'] using z
  apply bad bits
  intro k hk hk'
  rw [corr_agree n k _ u (fun i hi => (hh i hi).1),
      corr_agree n k _ v (fun i hi => (hh i hi).2)]
  have h := FromGolay.quadruple_corr n hn x y hx hy comp k
  rw [comp k hk hk'] at h
  change Golay.corr n k (FromGolay.Urow n x y) + Golay.corr n k (FromGolay.Vrow n x y) = 0
  omega

theorem reject_original (n : Nat) (hn : 1<n) (s t : Nat) (terms : List Term)
    (cert : certified n (s ^^^ (s &&& t)) (s &&& t) terms = true) (x y : Golay.Row)
    (hx : Golay.binary n x) (hy : Golay.binary n y)
    (hs : ∀ i, i<n → s.testBit i = decide (x i=y i))
    (ht : ∀ i, i<n → t.testBit i = decide (x i=y (n-1-i))) :
    ¬Golay.complementary n x y :=
  transfer n hn s t (rejection _ _ _ _ cert) x y hx hy hs ht

/-! For larger traces, first XOR the linear rows that have the same multiplier.
The small mask passed by the generator is verified against all original lags,
then multiplied just once. -/
private def packedLag (n u v k : Nat) :=
  let es := lagEdges n u v k
  key es ^^^ (if es.length/2%2=1 then 2^n else 0)

def packed (n u v : Nat) : List Nat → Nat
  | [] => 0
  | k::ks => packedLag n u v k ^^^ packed n u v ks

private theorem key_ok (n : Nat) (x : Assignment) (es : List E)
    (he : ∀ e ∈ es, bounds n e) :
    dot (varVal n x) (key es) (n+1) = decide (num x es%2=1) := by
  induction es with
  | nil => simp [key,num,sum_zero]
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    have hh := he (i,j) (by simp)
    have hi : i<n := hh.1
    have hj : j<n := hh.2
    rw [num,←step1,key,sum_xor,sum_xor,ih (fun f hf => he f (by simp [hf]))]
    simp [sum_atom,varVal,Nat.ne_of_lt hi,Nat.ne_of_lt hj,show i<n+1 by omega,
      show j<n+1 by omega,edgeVal]

private theorem packed_ok (n u v : Nat) (ks : List Nat) (x : Bits)
    (hk : ∀ k ∈ ks, 0<k ∧ k<n)
    (hc : Golay.complementary n (sparse u 0 x) (sparse v 0 x)) :
    dot (varVal n x) (packed n u v ks) (n+1) = false := by
  induction ks with
  | nil => simp [packed,sum_zero]
  | cons k ks ih =>
    rw [packed,sum_xor,ih (fun j hj => hk j (by simp [hj])),packedLag,sum_xor,
      key_ok _ _ _ (lag_bounds n u v k),target_count _ _ _ _ _ (hk k (by simp)) hc]
    split <;> simp_all [sum_atom,varVal,sum_zero]

private def scalar (n j i : Nat) :=
  if i=n then (if j=n then unit n else mon n j j) else timesVar n i j

private theorem scalar_ok (n : Nat) (x : Assignment) (j i : Nat) (hj : j≤n) (hi : i≤n) :
    value n x (scalar n j i) = (varVal n x i && varVal n x j) := by
  by_cases h : i=n
  · by_cases h' : j=n
    · simp [scalar,h,h',val_unit,varVal]
    · simp [scalar,h,h',val_mon _ _ _ _ (show j<n by omega) (show j<n by omega),varVal]
  · rw [scalar,if_neg h,timesVar_ok _ _ _ _ (show i<n by omega) hj]
    simp [varVal,h]

private def maskProduct (n j m : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if m.testBit i then maskProduct n j m i ^^^ scalar n j i
             else maskProduct n j m i

private theorem maskProduct_ok (n : Nat) (x : Assignment) (j m i : Nat) (hj : j≤n) (hi : i≤n+1) :
    value n x (maskProduct n j m i) = (dot (varVal n x) m i && varVal n x j) := by
  induction i with
  | zero => simp [maskProduct,val_zero,dot]
  | succ i ih =>
    have step := ih (by omega)
    cases hm : m.testBit i
    · simp [maskProduct,hm,dot,step]
    · rw [maskProduct,if_pos hm,val_xor,step,scalar_ok _ _ _ _ hj (by omega),dot,hm]
      cases dot (varVal n x) m i <;> cases varVal n x i <;> cases varVal n x j <;> rfl

/-- (multiplier variable, verified affine mask, selected parity lags). -/
abbrev Group := Nat × Nat × List Nat

def groupCheck (n u v : Nat) : Group → Bool := fun (j,m,ks) =>
  decide (j≤n) && ks.all (fun k => decide (0<k ∧ k<n)) && decide (packed n u v ks=m)

private def groupedValue (n : Nat) : List Group → Nat
  | [] => 0
  | (j,m,_)::gs => maskProduct n j m (n+1) ^^^ groupedValue n gs

private theorem grouped_zero (n u v : Nat) (gs : List Group) (x : Bits)
    (ok : ∀ g ∈ gs, groupCheck n u v g=true)
    (hc : Golay.complementary n (sparse u 0 x) (sparse v 0 x)) :
    value n x (groupedValue n gs)=false := by
  induction gs with
  | nil => exact val_zero ..
  | cons g gs ih =>
    obtain ⟨j,m,ks⟩ := g
    have h := ok (j,m,ks) (by simp)
    simp only [groupCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    rw [groupedValue,val_xor,ih (fun g hg => ok g (by simp [hg])),maskProduct_ok _ _ _ _ _ h.1.1 (by omega),
      ←h.2,packed_ok n u v ks x h.1.2 hc]
    rfl

def groupCertified (n u v : Nat) (second : List Nat) (gs : List Group) : Bool :=
  let terms : List Term := second.map (fun k => (k,none))
  gs.all (groupCheck n u v) && terms.all (allowed n) &&
    decide ((sumPolys n u v terms ^^^ groupedValue n gs)=unit n)

theorem grouped_original (n : Nat) (hn : 1<n) (s t : Nat) (second : List Nat) (gs : List Group)
    (cert : groupCertified n (s ^^^ (s &&& t)) (s &&& t) second gs = true) (x y : Golay.Row)
    (hx : Golay.binary n x) (hy : Golay.binary n y)
    (hs : ∀ i, i<n → s.testBit i = decide (x i=y i))
    (ht : ∀ i, i<n → t.testBit i = decide (x i=y (n-1-i))) :
    ¬Golay.complementary n x y := by
  apply transfer n hn s t _ x y hx hy hs ht
  intro bits hc
  simp only [groupCertified,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at cert
  have aux (ts : List Term) (h : ∀ q ∈ ts, allowed n q=true) :
      value n bits (sumPolys n (s ^^^ (s &&& t)) (s &&& t) ts) = false := by
    induction ts with
    | nil => exact val_zero ..
    | cons q ts ih =>
      rw [sumPolys,val_xor,poly_ok _ _ _ _ _ (h _ (by simp)) hc,
        ih (fun _ hm => h _ (by simp [hm]))]; rfl
  have claim := congrArg (value n bits) cert.2
  rw [val_unit,val_xor,aux _ cert.1.2,grouped_zero _ _ _ _ _ cert.1.1 hc] at claim
  contradiction

/-- Evaluation of an affine form encoded by a mask; bit n is its constant. -/
def affineVal (n : Nat) (x : Bits) (m : Nat) := dot (varVal n x) m (n+1)

theorem affine_xor (n : Nat) (x : Bits) (a b : Nat) :
    affineVal n x (a ^^^ b) = (affineVal n x a ^^ affineVal n x b) := sum_xor ..
theorem affine_zero (n : Nat) (x : Bits) : affineVal n x 0 = false := sum_zero ..

theorem affine_disagree (n i j : Nat) (hi : i<n) (hj : j<n) (x : Bits) :
    affineVal n x (2^i ^^^ 2^j ^^^ 2^n) = !(x i ^^ x j) := by
  rw [affine_xor,affine_xor]
  simp [affineVal,sum_atom,varVal,show i<n+1 by omega,show j<n+1 by omega,
    Nat.ne_of_lt hi,Nat.ne_of_lt hj]

theorem packed_valid (n u v : Nat) (ks : List Nat) (x : Bits)
    (hk : ∀ k ∈ ks, 0<k ∧ k<n)
    (hc : Golay.complementary n (sparse u 0 x) (sparse v 0 x)) :
    affineVal n x (packed n u v ks) = false := packed_ok n u v ks x hk hc

/-- A consequence of the quadratic lag equations may itself be affine. -/
def claimCertified (n u v m : Nat) (second : List Nat) (gs : List Group) : Bool :=
  let terms : List Term := second.map (fun k => (k,none))
  gs.all (groupCheck n u v) && terms.all (allowed n) &&
    decide ((sumPolys n u v terms ^^^ groupedValue n gs)=maskProduct n n m (n+1))

theorem claim_sound (n u v m : Nat) (second : List Nat) (gs : List Group)
    (cert : claimCertified n u v m second gs=true) (x : Bits)
    (hc : Golay.complementary n (sparse u 0 x) (sparse v 0 x)) :
    affineVal n x m=false := by
  simp only [claimCertified,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at cert
  have aux (ts : List Term) (h : ∀ q ∈ ts, allowed n q=true) :
      value n x (sumPolys n u v ts) = false := by
    induction ts with
    | nil => exact val_zero ..
    | cons q ts ih =>
      rw [sumPolys,val_xor,poly_ok _ _ _ _ _ (h _ (by simp)) hc,
        ih (fun _ hm => h _ (by simp [hm]))]; rfl
  have h := congrArg (value n x) cert.2
  rw [val_xor,aux _ cert.1.2,grouped_zero _ _ _ _ _ cert.1.1 hc,
    maskProduct_ok _ _ _ _ _ (by omega) (by omega)] at h
  simpa [affineVal,varVal] using h.symm

private theorem lag_end (n u v k : Nat) (e : E) (h : e ∈ lagEdges n u v k) :
    e.2 = e.1+k := by
  rcases List.mem_append.mp h with hu|hv
  · simp [edges] at hu
    obtain ⟨i,_,_,rfl⟩ := hu
    rfl
  · simp [edges] at hv
    obtain ⟨i,_,_,rfl⟩ := hv
    rfl

/-- Every selected negative edge consumes one of the exactly half negative
products permitted by a zero lag sum. Count only entries of the actual lag. -/
theorem too_many (n u v k : Nat) (starts : List Nat) (x : Bits)
    (validLag : 0<k ∧ k<n)
    (many : ((lagEdges n u v k).filter (fun e => starts.contains e.1)).length >
      (lagEdges n u v k).length/2)
    (force : ∀ i ∈ starts, (x i ^^ x (i+k)) = true)
    (hc : Golay.complementary n (sparse u 0 x) (sparse v 0 x)) : False := by
  have aux (es : List E) (he : ∀ e ∈ es, e.2=e.1+k) :
      (es.filter (fun e => starts.contains e.1)).length ≤ num x es := by
    induction es with
    | nil => simp [num]
    | cons e es ih =>
      have h := ih (fun a ha => he a (by simp [ha]))
      by_cases hm : e.1 ∈ starts
      · have hh : edgeVal x e = true := by
          rw [edgeVal,he e (by simp)]; exact force _ hm
        simp [num,hm,hh] at h ⊢; omega
      · simp [num,hm] at h ⊢; omega
  have h := aux (lagEdges n u v k) (lag_end n u v k)
  rw [target_count _ _ _ _ _ validLag hc] at h
  omega

theorem sparse_transfer (n : Nat) (hn : 1<n) (s t : Nat)
    (bad : ∀ bits, ¬Golay.complementary n (sparse (s ^^^ (s &&& t)) 0 bits)
      (sparse (s &&& t) 0 bits)) (x y : Golay.Row)
    (hx : Golay.binary n x) (hy : Golay.binary n y)
    (hs : ∀ i, i<n → s.testBit i = decide (x i=y i))
    (ht : ∀ i, i<n → t.testBit i = decide (x i=y (n-1-i))) :
    ¬Golay.complementary n x y := transfer n hn s t bad x y hx hy hs ht

#print axioms grouped_original
end QuadraticSigns
