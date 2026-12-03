import FromGolay

namespace OddAffineSymmetry
open Golay GolaySelector FromGolay

/-- XOR of a finite consecutive block. -/
def total (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => total f n ^^ f n

private theorem total_congr {f g : Nat → Bool} (n : Nat)
    (h : ∀ j, j<n → f j=g j) : total f n=total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,ih (fun j hj => h j (by omega)),h n (by omega)]

private theorem total_xor (a b : Nat → Bool) (n : Nat) :
    total (fun j => a j ^^ b j) n= (total a n ^^ total b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total,ih]
    cases total a n <;> cases total b n <;> cases a n <;> cases b n <;> rfl

def period (n : Nat) (f : Nat → Bool) (i : Int) := f (i % (n:Int)).toNat

/-- The first argument is one finite period. The second is its partner
as a periodic function on the integer index line. -/
def cyclic (n : Nat) (s : Nat → Bool) (t : Int → Bool) (k : Int) :=
  total (fun j => s j && t (k-j)) n

/-- Translating or complementing one factor translates the cyclic
convolution, with a possible constant correction at every coefficient. -/
theorem cyclic_translation (n : Nat) (s : Nat → Bool) (t : Int → Bool)
    (d : Int) (e : Bool) (h : ∀ i, t (i+d)= (t i ^^ e)) (k : Int) :
    cyclic n s t (k+d)= (cyclic n s t k ^^ total (fun j => s j && e) n) := by
  rw [cyclic,cyclic,←total_xor]
  apply total_congr
  intro j _
  rw [show k+d-(j:Int)=(k-j)+d by omega,h]
  cases s j <;> cases t (k-j) <;> cases e <;> rfl

def spike (n : Nat) (h k : Int) := decide ((k-h) % (n:Int)=0)

private theorem spike_pos (n : Nat) (h t : Int) (hp : 0<t) (hlt : t<n) :
    spike n h (h+t)=false := by
  simp [spike,show h+t-h=t by omega,Int.emod_eq_of_lt (by omega : 0≤t) hlt,Int.ne_of_gt hp]

private theorem spike_neg (n : Nat) (h t : Int) (hp : 0<t) (hlt : t<n) :
    spike n h (h-t)=false := by
  have a : (-t) % (n:Int)=n-t := by
    rw [Int.emod_eq_add_self_emod,show -t+(n:Int)=n-t by omega,Int.emod_eq_of_lt] <;> omega
  simp [spike,show h-t-h= -t by omega,a,show (n:Int)-t≠0 by omega]

/-- A cyclic singleton on at least three points admits no nonzero
translation preserving or complementing its Boolean coefficients. -/
theorem spike_rigid (n : Nat) (hn : 2<n) (h d : Int) (hd : 0<d) (hu : d<n)
    (e : Bool) (H : ∀ k, spike n h (k+d)= (spike n h k ^^ e)) : False := by
  have hc := H h
  rw [spike_pos n h d hd hu,show spike n h h=true by simp [spike]] at hc
  have he : e=true := by cases e <;> trivial
  subst e
  by_cases one : d=1
  · subst d
    have a:=H (h-2)
    rw [show h-2+1=h-1 by omega,spike_neg n h 1 (by decide) (by omega),
      spike_neg n h 2 (by decide) (by omega)] at a
    contradiction
  · have a:=H (h-1)
    rw [show h-1+d=h+(d-1) by omega,spike_pos n h (d-1) (by omega) (by omega),
      spike_neg n h 1 (by decide) (by omega)] at a
    contradiction

/-- From the cyclic singleton-plus-constant convolution identity, a
selector cannot be fixed or complemented by any nonidentity translation. -/
theorem no_signed_translation (n : Nat) (hn : 2<n) (s : Nat → Bool) (t : Int → Bool)
    (h : Int) (c : Bool) (id : ∀ k, cyclic n s t k= (spike n h k ^^ c))
    (d : Int) (hd : 0<d) (hu : d<n) (e : Bool) :
    ¬ ∀ i, t (i+d)= (t i ^^ e) := by
  intro sym
  apply spike_rigid n hn h d hd hu (total (fun j => s j && e) n)
  intro k
  have a:=cyclic_translation n s t d e sym k
  rw [id,id] at a
  revert a
  generalize spike n h (k+d)=x, spike n h k=y, total (fun j => s j && e) n=z
  cases x <;> cases y <;> cases c <;> cases z <;> decide

#print axioms no_signed_translation


private theorem total_head (f : Nat → Bool) (n : Nat) :
    total f (n+1) = (f 0 ^^ total (fun j => f (j+1)) n) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih,total,Bool.xor_assoc]

private theorem total_zero (n : Nat) : total (fun _ => false) n=false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,ih]

private theorem mul_zero (t : Coefficients) (k : Nat) : mul (fun _=>false) t k=false := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [mul,tail] using ih

private theorem mul_total (n k : Nat) (s t : Coefficients) (hs : ∀ i, n≤i → s i=false) :
    mul s t k=total (fun j => if j≤k then s j && t (k-j) else false) n := by
  induction n generalizing k s with
  | zero =>
    have hz : s=fun _=>false := by funext i; exact hs i (by omega)
    rw [hz,mul_zero]; rfl
  | succ n ih =>
    rw [total_head]
    cases k with
    | zero =>
      simp [mul,show ∀ j : Nat, ¬j+1≤0 by omega,total_zero]
    | succ k =>
      rw [mul,ih k (tail s) (by intro i hi; exact hs (i+1) (by omega))]
      simp [tail,Nat.succ_le_succ_iff]

private theorem period_sub (n l i : Nat) (_hn : 0<n) (hl : l<n) (hi : i<n)
    (f : Nat → Bool) : period n f ((l:Int)-i)=
      if i≤l then f (l-i) else f (l+n-i) := by
  unfold period
  split
  next h =>
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    congr 1; omega
  next h =>
    rw [Int.emod_eq_add_self_emod,Int.emod_eq_of_lt (by omega) (by omega)]
    congr 1; omega

/-- Folding an ordinary product of two length-n coefficient vectors
gives its cyclic convolution at the chosen residue. -/
theorem fold_product (n l : Nat) (hl : l<n) (s t : Coefficients)
    (hs : ∀ j, n≤j → s j=false) (ht : ∀ j, n≤j → t j=false) :
    cyclic n s (period n t) l = (mul s t l ^^ mul s t (l+n)) := by
  rw [cyclic,mul_total n l s t hs,mul_total n (l+n) s t hs,←total_xor]
  apply total_congr
  intro j hj
  rw [period_sub n l j (by omega) hl hj]
  by_cases h : j≤l
  · simp [h,show j≤l+n by omega,ht (l+n-j) (by omega)]
  · simp [h,show j≤l+n by omega]

private theorem total_reverse (n : Nat) (f : Nat → Bool) :
    total (fun i => f (n-1-i)) n=total f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [total_head,total]
    simp only [Nat.add_sub_cancel,Nat.sub_zero]
    have eq : total (fun j => f (n-(j+1))) n=total (fun j => f (n-1-j)) n := by
      apply total_congr; intro j hj; congr 1 <;> omega
    rw [eq,ih,Bool.xor_comm]

private theorem total_split (f : Nat → Bool) (a b : Nat) :
    total f (a+b)=(total f a ^^ total (fun j => f (a+j)) b) := by
  induction b with
  | zero => simp [total]
  | succ b ih => rw [show a+(b+1)=(a+b)+1 by omega,total,ih,total,Bool.xor_assoc]

/-- A constant first factor convolves to one constant coefficient. -/
theorem cyclic_ones (n l : Nat) (hl : l<n) (v : Coefficients) :
    cyclic n (unitRow n) (period n v) l=total v n := by
  have hrev (a b : Nat) :
      total (fun j => v (a+(b-1-j))) b=total (fun j => v (a+j)) b :=
    total_reverse b (fun j => v (a+j))
  unfold cyclic
  have z : n=(l+1)+(n-(l+1)) := by omega
  let f := fun j => unitRow n j && period n v ((l:Int)-j)
  change total f n=total v n
  have splitN (q : Nat → Bool) : total q n =
      (total q (l+1) ^^ total (fun j => q (l+1+j)) (n-(l+1))) :=
    (congrArg (total q) z).trans (total_split q _ _)
  rw [splitN f,splitN v]
  dsimp only [f]
  congr 1
  · rw [←total_reverse (l+1) v]
    apply total_congr; intro j hj
    simp [unitRow,show j<n by omega,period_sub n l j (by omega) hl (by omega),show j≤l by omega]
  · rw [←hrev (l+1) (n-(l+1))]
    apply total_congr; intro j hj
    simp only [unitRow,decide_eq_true (show l+1+j<n by omega),Bool.true_and,
      period_sub n l (l+1+j) (by omega) hl (by omega),if_neg (show ¬l+1+j≤l by omega)]
    congr 1 <;> omega


private theorem shift_input (n : Nat) (s t : Coefficients) (k : Int) :
    cyclic n s (period n t) k=cyclic n s (period n t) (k % n) := by
  apply total_congr
  intro j _
  unfold period
  simp only [Int.sub_emod,Int.emod_emod]

private theorem spike_residue (n : Nat) (hn : 0<n) (k : Int) :
    spike n (n-1) k=decide (k % n=(n:Int)-1) := by
  unfold spike
  have eq : (k-((n:Int)-1)) % n=((k%n)-((n:Int)-1))%n := by
    simp only [Int.sub_emod,Int.emod_emod]
  rw [eq]
  have hp:=Int.emod_nonneg k (by omega : (n:Int)≠0)
  have hu:=Int.emod_lt_of_pos k (by omega : (0:Int)<n)
  by_cases h : k%n=(n:Int)-1
  · simp [h]
  · rw [Int.emod_eq_add_self_emod,Int.emod_eq_of_lt (by omega) (by omega)]
    simp [h,show k%(n:Int)-((n:Int)-1)+n≠0 by omega]

/-- The singleton-plus-constant cyclic product follows from the
aperiodic equations for the two original binary rows. -/
theorem golay_cyclic (n : Nat) (hn : 2<n) (hodd : n/2%2=1)
    (x y : Row) (hx : binary n x) (hy : binary n y) (hc : complementary n x y) :
    let s:=agree n x y
    let t:=agree n x (reflect n y)
    ∀ k, cyclic n s (period n t) k =
      (spike n ((n:Int)-1) k ^^ total (fun j => s j && t j) n) := by
  let s:=agree n x y
  let t:=agree n x (reflect n y)
  let v:=fun j => s j && t j
  have hs : ∀ j, n≤j → s j=false := by intro j hj; simp [s,agree,show ¬j<n by omega]
  have ht : ∀ j, n≤j → t j=false := by intro j hj; simp [t,agree,show ¬j<n by omega]
  have hv : ∀ j, n≤j → v j=false := by intro j hj; simp [v,hs j hj]
  have hj : ∀ j, n≤j → unitRow n j=false := by intro j hj; simp [unitRow,show ¬j<n by omega]
  have hpar : parity ((n/2 : Nat) : Int)=true := by simp [parity]; omega
  change ∀ k : Int, cyclic n s (period n t) k = (spike n ((n:Int)-1) k ^^ total v n)
  intro k
  let l:Nat := (k%(n:Int)).toNat
  have hk0:=Int.emod_nonneg k (by omega : (n:Int)≠0)
  have hk1:=Int.emod_lt_of_pos k (by omega : (0:Int)<n)
  have hl : l<n := by dsimp [l]; omega
  have he : k%(n:Int)=(l:Int) := by dsimp [l]; omega
  change cyclic n s (period n t) k = (spike n ((n:Int)-1) k ^^ total v n)
  rw [shift_input,he,fold_product n l hl s t hs ht,spike_residue n (by omega),he]
  have b := from_golay n (by omega) x y hx hy hc l
  have c := from_golay n (by omega) x y hx hy hc (l+n)
  change (mul s t l ^^ mul (unitRow n) v l)=_ at b
  change (mul s t (l+n) ^^ mul (unitRow n) v (l+n))=_ at c
  rw [if_neg (show l+n≠n-1 by omega)] at c
  rw [hpar] at b
  have a:=cyclic_ones n l hl v
  rw [fold_product n l hl _ _ hj hv] at a
  rw [←a]
  by_cases H : l=n-1
  · rw [if_pos H] at b
    simp only [decide_eq_true (show (l:Int)=n-1 by omega),Bool.true_xor]
    revert b c
    generalize mul s t l=a, mul s t (l+n)=b, mul (unitRow n) v l=c, mul (unitRow n) v (l+n)=d
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  · rw [if_neg H] at b
    simp only [decide_eq_false (show (l:Int)≠n-1 by omega),Bool.false_xor]
    revert b c
    generalize mul s t l=a, mul s t (l+n)=b, mul (unitRow n) v l=c, mul (unitRow n) v (l+n)=d
    cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem golay_reversed_agreement_rigid (n : Nat) (hn : 2<n) (ho : n/2%2=1)
    (x y : Row) (hx : binary n x) (hy : binary n y) (hc : complementary n x y)
    (d : Int) (hd : 0<d) (hu : d<n) (e : Bool) :
    ¬ ∀ i, period n (agree n x (reflect n y)) (i+d) =
      (period n (agree n x (reflect n y)) i ^^ e) :=
  no_signed_translation n hn _ _ _ _ (golay_cyclic n hn ho x y hx hy hc) d hd hu e

theorem golay_agreement_rigid (n : Nat) (hn : 2<n) (ho : n/2%2=1)
    (x y : Row) (hx : binary n x) (hy : binary n y) (hc : complementary n x y)
    (d : Int) (hd : 0<d) (hu : d<n) (e : Bool) :
    ¬ ∀ i, period n (agree n x y) (i+d)=(period n (agree n x y) i ^^ e) := by
  have hb : binary n (reflect n y) := by
    intro i hi; simpa [reflect,intReverse,show i≤n-1 by omega] using hy (n-1-i) (by omega)
  have hh : complementary n x (reflect n y) := by
    intro k hk hkn; rw [corr_reflect]; exact hc k hk hkn
  have eq : agree n x (reflect n (reflect n y))=agree n x y := by
    funext i
    by_cases hi : i<n
    · simp [agree,reflect,intReverse,show i≤n-1 by omega,show n-1-(n-1-i)=i by omega]
    · simp [agree,hi]
  simpa only [eq] using golay_reversed_agreement_rigid n hn ho x (reflect n y) hx hb hh d hd hu e

#print axioms golay_agreement_rigid

/-- Signed action of an affine map on a periodic Boolean mask. -/
def Signed (n : Nat) (s : Coefficients) (u b : Int) (e : Bool) :=
  ∀ i, period n s (u*i+b)=(period n s i ^^ e)

/-- The affine map is onto the residue classes. -/
def Onto (n : Nat) (u b : Int) :=
  ∀ j : Int, ∃ i : Int, (u*i+b)%n=j%n

def Rigid (n : Nat) (s : Coefficients) :=
  ∀ (d : Int), 0<d → d<n → ∀ e : Bool,
    ¬ ∀ i, period n s (i+d)=(period n s i ^^ e)

private theorem peq {n : Nat} {s : Coefficients} {i j : Int}
    (eq : i%n=j%n) : period n s i=period n s j := by simp only [period,eq]

private theorem add_congr_mod {n : Nat} {i j : Int} (h : i%n=j%n) (k : Int) :
    (i+k)%n=(j+k)%n := by
  simp only [Int.add_emod i,Int.add_emod j,h]

/-- Signed affine symmetries of a translation-rigid mask have unique
offsets above each invertible multiplier, even if the signs may differ. -/
theorem offsets_unique (n : Nat) (hn : 0<n) (s : Coefficients)
    (rig : Rigid n s) (u b a : Int) (sur : Onto n u b)
    (e f : Bool) (hb : Signed n s u b e) (ha : Signed n s u a f) : a%n=b%n := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Classical.byContradiction
  intro bad
  let d := (a-b) % (n:Int)
  have hd : 0<d := by have h:=Int.emod_nonneg (a-b) (by omega : (n:Int)≠0); dsimp [d]; omega
  have hu : d<n := Int.emod_lt_of_pos _ (by omega)
  apply rig d hd hu (e ^^ f)
  intro j
  obtain ⟨i,h⟩:=sur j
  have eq1 : period n s j=period n s (u*i+b) := peq h.symm
  have eq2 : period n s (j+d)=period n s (u*i+a) := by
    apply peq
    rw [show u*i+a=(u*i+b)+(a-b) by omega,←add_congr_mod h]
    simp [d]
  rw [eq1,eq2,hb,ha]
  cases period n s i <;> cases e <;> cases f <;> rfl

/-- Every signed affine permutation of a translation-rigid mirror
selector commutes with reversal. -/
theorem affine_center (n : Nat) (hn : 0<n) (s : Coefficients)
    (rig : Rigid n s) (mirror : ∀ i : Int, period n s (-1-i)= !period n s i)
    (u b : Int) (sur : Onto n u b) (e : Bool) (sym : Signed n s u b e) :
    (2*b)%n=(u-1)%n := by
  have conj : Signed n s u (u-1-b) e := by
    intro i
    have eq : u*i+(u-1-b)= -1-(u*(-1-i)+b) := by rw [Int.mul_sub]; simp; omega
    rw [eq,mirror,sym,mirror]
    cases period n s i <;> cases e <;> rfl
  have h := offsets_unique n hn s rig u b (u-1-b) sur e e sym conj
  have t:=add_congr_mod h b
  rwa [show u-1-b+b=u-1 by omega,show b+b=2*b by omega,eq_comm] at t

theorem no_fixed_reflection (n : Nat) (hn : 0<n) (s : Coefficients) (rig : Rigid n s)
    (mirror : ∀ i : Int, period n s (-1-i)= !period n s i) (b : Int) :
    ¬Signed n s (-1) b false := by
  intro fixed
  have rev : Signed n s (-1) (-1) true := by
    intro i
    change period n s ((-1)*i+(-1))=(period n s i ^^ true)
    rw [show (-1:Int)*i+(-1)= -1-i by omega,mirror,Bool.xor_true]
  have onto : Onto n (-1) (-1) := by
    intro j; exact ⟨-1-j,by rw [show (-1:Int)*(-1-j)+(-1)=j by omega]⟩
  have h:=offsets_unique n hn s rig (-1) (-1) b onto true false rev fixed
  have same : period n s b=period n s (-1) := peq h
  have a:=fixed 0
  have c:=mirror 0
  simp only [Int.mul_zero,Int.zero_add,Bool.xor_false] at a
  simp only [Int.sub_zero] at c
  rw [same,c] at a
  cases v : period n s 0 <;> simp [v] at a

private theorem period_mirror (n : Nat) (hn : 0<n) (s : Coefficients)
    (mir : ∀ i, i<n → s (n-1-i)= !s i) (j : Int) :
    period n s (-1-j)= !period n s j := by
  have h0:=Int.emod_nonneg j (by omega : (n:Int)≠0)
  have h1:=Int.emod_lt_of_pos j (by omega : (0:Int)<n)
  have congrMod : (-1-j)%n=(-1-(j%n))%n := by simp
  have h : (-1-j)%(n:Int)=(n:Int)-1-j%n := by
    rw [congrMod,Int.emod_eq_add_self_emod,Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  unfold period
  rw [h,show ((n:Int)-1-j%n).toNat=n-1-(j%n).toNat by omega]
  exact mir _ (by omega)

private theorem actual_mirror (n : Nat) (hn : 2<n) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y) :
    ∀ i : Int, period n (agree n x y) (-1-i)= !period n (agree n x y) i := by
  apply period_mirror n (by omega)
  intro i hi
  have hm:=mirror_agreement n (by omega) x y hx hy hc i hi
  have hj : n-1-i<n := by omega
  by_cases h : x i=y i
  · simp [agree,hi,hj,h,hm.mp h]
  · have q : x (n-1-i)=y (n-1-i) := by omega
    simp [agree,hi,hj,h,q]

/-- Directly for the binary rows, an affine selector symmetry must have
the centered offset and a cyclic reflection cannot fix agreement. -/
theorem original_affine (n : Nat) (hn : 2<n) (ho : n/2%2=1)
    (x y : Row) (hx : binary n x) (hy : binary n y) (hc : complementary n x y) :
    let s:=agree n x y
    (∀ (u b : Int) (e : Bool), Onto n u b → Signed n s u b e → (2*b)%n=(u-1)%n) ∧
    (∀ b, ¬Signed n s (-1) b false) := by
  have r : Rigid n (agree n x y) := golay_agreement_rigid n hn ho x y hx hy hc
  have m := actual_mirror n hn x y hx hy hc
  exact ⟨fun u b e perm h => affine_center n (by omega) _ r m u b perm e h,
    no_fixed_reflection n (by omega) _ r m⟩

#print axioms original_affine

private def sumZ (n : Nat) (f : Int → Bool) := total (fun j => f j) n
private def Per (n : Nat) (f : Int → Bool) := ∀ j, f (j+n)=f j
private def C (n : Nat) (a b : Int → Bool) (k : Int) := sumZ n fun j => a j && b (k-j)

private theorem per_lift (n : Nat) (a : Coefficients) : Per n (period n a) := by
  intro j; unfold period; simp

private theorem sum_congr {n : Nat} {f g : Int → Bool} (h : ∀ i, f i=g i) :
    sumZ n f=sumZ n g := by unfold sumZ; apply total_congr; intro i _; exact h i

private theorem sum_xor (n : Nat) (a b : Int → Bool) :
    sumZ n (fun i => a i ^^ b i)=(sumZ n a ^^ sumZ n b) := total_xor _ _ _

private theorem sum_and (n : Nat) (e : Bool) (f : Int → Bool) :
    sumZ n (fun i => e && f i)=(e && sumZ n f) := by
  cases e <;> simp [sumZ,total_zero]

private theorem sum_exchange (n m : Nat) (a : Nat → Nat → Bool) :
    total (fun i => total (a i) m) n=total (fun j => total (fun i => a i j) n) m := by
  induction n with
  | zero => simpa only [total] using (total_zero m).symm
  | succ n ih => simp only [total,ih]; exact (total_xor _ _ _).symm

private theorem sum_shift (n : Nat) (f : Int → Bool) (hp : Per n f) (k : Int) :
    sumZ n (fun i => f (k+i))=sumZ n f := by
  let B:=fun (j:Int) => total (fun i => f (j+i)) n
  have step (j : Int) : B (j+1)=B j := by
    have eq:=total_head (fun (i : Nat) => f (j+i)) n
    rw [total] at eq
    have v : total (fun i : Nat => f (j+((i+1:Nat):Int))) n=B (j+1) := by
      apply total_congr; intro i _; congr 1; omega
    change (B j ^^ f (j+n))=(f (j+0) ^^ _) at eq
    rw [hp,Int.add_zero,v] at eq
    revert eq; generalize B j=a, B (j+1)=b, f j=c
    cases a <;> cases b <;> cases c <;> decide
  have base : B 0=sumZ n f := by simp [B,sumZ]
  change B k=sumZ n f
  cases k with
  | ofNat k =>
    induction k with
    | zero => exact base
    | succ k ih => exact (step k).trans ih
  | negSucc k =>
    induction k with
    | zero =>
      have h:=step (-1)
      exact (by simpa using h.symm : B (-1)=B 0) |>.trans base
    | succ k ih =>
      have h:=step (Int.negSucc (k+1))
      exact (by simpa [Int.negSucc_eq] using h.symm : B (Int.negSucc (k+1))=B (Int.negSucc k)) |>.trans ih

private theorem compose (n : Nat) (s t f : Int → Bool) (hs : Per n s) (ht : Per n t) (k : Int) :
    C n (C n f s) t k=C n f (C n s t) k := by
  change sumZ n (fun i => (sumZ n fun j => f j && s (i-j)) && t (k-i)) =
    sumZ n (fun j => f j && sumZ n (fun i => s i && t (k-j-i)))
  calc
    _ = sumZ n (fun i => sumZ n fun j => (f j && s (i-j)) && t (k-i)) := by
      apply sum_congr; intro i
      cases h : t (k-i) <;> simp [h,sumZ,total_zero]
    _ = sumZ n (fun j => sumZ n fun i => (f j && s (i-j)) && t (k-i)) :=
      sum_exchange n n _
    _ = _ := by
      apply sum_congr; intro j
      simp only [Bool.and_assoc,sum_and]
      congr 1
      let P := fun i : Int => s i && t (k-j-i)
      have hp : Per n P := by
        intro i
        have eq : k-j-(i+n)+(n:Int)=k-j-i := by omega
        have h:=ht (k-j-(i+n))
        rw [eq] at h
        change (s (i+n) && t (k-j-(i+n)))=(s i && t (k-j-i))
        rw [hs i,h]
      calc
        _ = sumZ n (fun i => P (-j+i)) := by
          apply sum_congr; intro i; simp only [P]; congr 1 <;> congr 1 <;> omega
        _ = _ := sum_shift n P hp (-j)


private theorem per_mod (n : Nat) (f : Int → Bool) (p : Per n f) (k : Int) :
    f k=f (k%n) := by
  have times (i a : Int) : f (i+n*a)=f i := by
    cases a with
    | ofNat a =>
      induction a with
      | zero => simp
      | succ a ih =>
        rw [show Int.ofNat (a+1)=Int.ofNat a+1 by rfl,Int.mul_add,Int.mul_one,←Int.add_assoc,p]; exact ih
    | negSucc a =>
      induction a with
      | zero =>
        have h:=p (i-(n:Int))
        simpa [Int.negSucc_eq,show i-(n:Int)+n=i by omega] using h.symm
      | succ a ih =>
        have h:=p (i+n*(Int.negSucc (a+1)))
        have aa : i+n*Int.negSucc (a+1)+n=i+n*Int.negSucc a := by
          rw [show Int.negSucc (a+1)=Int.negSucc a-1 by omega,Int.mul_sub,Int.mul_one]; omega
        rw [aa] at h
        exact h.symm.trans ih
  conv => lhs; rw [←Int.emod_add_ediv k n]
  apply times

private theorem sum_reverse_shift (n : Nat) (_hn : 0<n) (f : Int → Bool) (p : Per n f) (k : Int) :
    sumZ n (fun j => f (k-j))=sumZ n f := by
  unfold sumZ
  rw [←total_reverse n (fun j : Nat => f (k-j))]
  apply Eq.trans (b := total (fun j : Nat => f ((k-((n:Int)-1))+j)) n)
  · apply total_congr; intro i hi; congr 1; omega
  · exact sum_shift n f p _

private theorem total_delta (n i : Nat) (f : Nat → Bool) :
    total (fun j => if j=i then f j else false) n=(if i<n then f i else false) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    by_cases h : n=i
    · subst i; simp
    · by_cases h' : i<n <;> simp [h,h',show (i<n+1)↔i<n by omega]

private theorem conv_spike (n : Nat) (hn : 0<n) (f : Int → Bool) (hf : Per n f) (h k : Int) :
    C n f (spike n h) k=f (k-h) := by
  let l:Nat:=((k-h)%(n:Int)).toNat
  have p0:=Int.emod_nonneg (k-h) (by omega : (n:Int)≠0)
  have p1:=Int.emod_lt_of_pos (k-h) (by omega : (0:Int)<n)
  have hl : l<n := by dsimp [l]; omega
  change total _ n=_
  apply Eq.trans (b := total (fun j : Nat => if j=l then f j else false) n)
  · apply total_congr; intro i hi
    have modiff : (k-(i:Int)-h)%(n:Int)=0 ↔ i=l := by
      rw [show k-(i:Int)-h=(k-h)-i by omega,←Int.emod_eq_emod_iff_emod_sub_eq_zero,
        Int.emod_eq_of_lt (by omega : 0≤(i:Int)) (by omega : (i:Int)<n)]
      dsimp [l]; omega
    simp only [spike,modiff]
    by_cases eq:i=l <;> simp [eq]
  · rw [total_delta,if_pos hl,per_mod n f hf (k-h)]
    congr 1; dsimp [l]; omega

private theorem kernel_constant (n : Nat) (hn : 0<n) (s t f : Int → Bool)
    (hs : Per n s) (ht : Per n t) (hf : Per n f) (h : Int) (c d : Bool)
    (prod : ∀ k, C n s t k=(spike n h k ^^ c))
    (ker : ∀ k, C n f s k=d) : ∃ e, ∀ k, f k=e := by
  refine ⟨(d && sumZ n t) ^^ sumZ n (fun j => f j && c),?_⟩
  intro i
  let k:=i+h
  have lin:=compose n s t f hs ht k
  have lhs : C n (C n f s) t k=(d && sumZ n t) := by
    change sumZ n _=_
    simp only [ker,sum_and,sum_reverse_shift n hn t ht]
  have rhs : C n f (C n s t) k=(f (k-h) ^^ sumZ n (fun j => f j && c)) := by
    change sumZ n _=_
    rw [←conv_spike n hn f hf h k]
    change _=(sumZ n (fun j => f j && spike n h (k-j)) ^^ _)
    rw [←sum_xor]
    apply sum_congr; intro j; rw [prod]
    cases f j <;> cases spike n h (k-j) <;> cases c <;> rfl
  rw [lhs,rhs,show k-h=i by dsimp [k]; omega] at lin
  revert lin; generalize (d && sumZ n t)=a, f i=b, sumZ n (fun j => f j && c)=v
  cases a <;> cases b <;> cases v <;> decide


/-- Injectivity and surjectivity of the ordinary affine residue permutation. -/
structure AffinePerm (n : Nat) (u b : Int) : Prop where
  onto : Onto n u b
  inj : ∀ i j : Int, (u*i+b)%n=(u*j+b)%n → i%n=j%n

private theorem residue_bounds (n : Nat) (hn : 0<n) (i : Int) :
    ((i%n).toNat : Int)=i%n ∧ (i%n).toNat<n := by
  have h:=Int.emod_nonneg i (by omega : (n:Int)≠0)
  have q:=Int.emod_lt_of_pos i (by omega : (0:Int)<n)
  omega

private theorem affine_reindex (n : Nat) (hn : 0<n) (u b : Int) (perm : AffinePerm n u b)
    (f : Int → Bool) (hf : Per n f) :
    sumZ n (fun j => f (u*j+b))=sumZ n f := by
  let g := fun (i:Nat) => ((u*i+b)%n).toNat
  have bound (i : Nat) : g i<n := (residue_bounds n hn _).2
  have inj (i j : Nat) (hi:i<n) (hj:j<n) (h:g i=g j) : i=j := by
    have h1 : (u*i+b)%(n:Int)=(u*j+b)%n := by
      have a:= (residue_bounds n hn (u*i+b)).1
      have z:= (residue_bounds n hn (u*j+b)).1
      dsimp [g] at h; omega
    have a:=perm.inj i j h1
    rw [Int.emod_eq_of_lt (by omega) (by omega : (i:Int)<n),
        Int.emod_eq_of_lt (by omega) (by omega : (j:Int)<n)] at a
    omega
  have onto (j:Nat) (hj:j<n) : ∃ i : Nat, i<n ∧ g i=j := by
    obtain ⟨i,hi⟩:=perm.onto j
    have a:=residue_bounds n hn i
    refine ⟨(i%n).toNat,a.2,?_⟩
    dsimp [g]
    rw [a.1]
    have h : (u*(i%n)+b)%(n:Int)=(u*i+b)%n := by simp [Int.add_emod,Int.mul_emod]
    rw [h,hi,Int.emod_eq_of_lt (by omega) (by omega : (j:Int)<n)]
    simp
  let M := fun (i j:Nat) => if j=g i then f j else false
  have first (i:Nat) : total (M i) n=f (u*i+b) := by
    rw [show total (M i) n=total (fun j : Nat => if j=g i then f j else false) n by rfl,
      total_delta,if_pos (bound i),per_mod n f hf (u*i+b)]
    congr 1; exact (residue_bounds n hn _).1
  have second (j:Nat) (hj:j<n) : total (fun i => M i j) n=f j := by
    obtain ⟨a,ha,h⟩:=onto j hj
    apply Eq.trans (b:=total (fun i : Nat => if i=a then f j else false) n)
    · apply total_congr; intro i hi
      have eq : j=g i ↔ i=a := ⟨fun e => inj i a hi ha (e.symm.trans h.symm),
        fun e => by subst i; exact h.symm⟩
      simp [M,eq]
    · simpa only [if_pos ha] using total_delta n a (fun _ => f j)
  change total _ n=total _ n
  apply Eq.trans (b:=total (fun i => total (M i) n) n)
  · apply total_congr; intro i _; exact (first i).symm
  · rw [sum_exchange]
    apply total_congr; exact second

private theorem per_congr {n : Nat} {f : Int → Bool} (h : Per n f) {a b : Int}
    (eq : a%n=b%n) : f a=f b := by rw [per_mod n f h a,per_mod n f h b,eq]

private theorem per_affine (n : Nat) (f : Int → Bool) (h : Per n f) (u b : Int) :
    Per n (fun i => f (u*i+b)) := by
  intro j; apply per_congr h
  simp [Int.mul_add,Int.add_emod]

private theorem conv_comm (n : Nat) (hn : 0<n) (s t : Int → Bool) (hs : Per n s) (ht : Per n t)
    (k : Int) : C n s t k=C n t s k := by
  let F:=fun i => s i && t (k-i)
  have h : Per n F := by
    intro i
    have v:=ht (k-(i+n))
    rw [show k-(i+n)+(n:Int)=k-i by omega] at v
    change (s (i+n) && t (k-(i+n)))=(s i && t (k-i))
    rw [hs i,v]
  change sumZ n F=_
  rw [←sum_reverse_shift n hn F h k]
  apply sum_congr; intro j
  simp only [F,show k-(k-j)=j by omega,Bool.and_comm]

private theorem affine_covariance (n : Nat) (hn : 0<n) (s t : Int → Bool)
    (hs : Per n s) (ht : Per n t) (u b : Int) (perm : AffinePerm n u b) (k : Int) :
    C n (fun i=>s (u*i+b)) (fun i=>t (u*i+b)) k=C n s t (u*k+2*b) := by
  let F:=fun i => s i && t (u*k+2*b-i)
  have h : Per n F := by
    intro i
    have v:=ht (u*k+2*b-(i+n))
    rw [show u*k+2*b-(i+n)+(n:Int)=u*k+2*b-i by omega] at v
    change (s (i+n) && t (u*k+2*b-(i+n)))=(s i && t (u*k+2*b-i))
    rw [hs i,v]
  change _=sumZ n F
  rw [←affine_reindex n hn u b perm F h]
  apply sum_congr; intro j
  simp only [F,Int.mul_sub]
  congr 2 <;> omega


private theorem spike_centered (n : Nat) (u b : Int) (p : AffinePerm n u b)
    (cen : (2*b)%n=(u-1)%n) (k : Int) :
    spike n (-1) (u*k+2*b)=spike n (-1) k := by
  have h : (u*(-1)+b+b)%n=(-1:Int)%n := by
    rw [show u*(-1)+b+b=2*b+(-u) by omega,add_congr_mod cen,
      show u-1+(-u)= -1 by omega]
  unfold spike
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [←Int.emod_eq_emod_iff_emod_sub_eq_zero,←Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show u*k+2*b=u*k+b+b by omega,←h,Int.emod_add_cancel_right]
  constructor
  · exact fun he => (p.inj k (-1) he).trans h.symm
  · intro he
    have eq:=he.trans h
    apply add_congr_mod _ b
    calc
      (u*k)%(n:Int)=((u%n)*(k%n))%n := Int.mul_emod ..
      _=((u%n)*((-1:Int)%n))%n := by rw [eq]
      _=(u*(-1))%n := (Int.mul_emod ..).symm

private theorem conv_lift (n : Nat) (s t : Coefficients) (k : Int) :
    C n (period n s) (period n t) k=cyclic n s (period n t) k := by
  apply total_congr; intro i hi
  simp [period,Int.emod_eq_of_lt (by omega : 0≤(i:Int)) (by omega : (i:Int)<n)]

private theorem transfer (n : Nat) (hn : 0<n) (s t : Int → Bool) (hs : Per n s) (ht : Per n t)
    (u b : Int) (p : AffinePerm n u b) (cen : (2*b)%n=(u-1)%n) (c e : Bool)
    (prod : ∀ k, C n s t k=(spike n (-1) k ^^ c))
    (sym : ∀ i, s (u*i+b)=(s i ^^ e)) : ∃ d, ∀ i, t (u*i+b)=(t i ^^ d) := by
  let g:=fun i => t (u*i+b)
  let f:=fun i => g i ^^ t i
  have hg : Per n g := per_affine n t ht u b
  have hf : Per n f := by intro i; change (g (i+n) ^^ t (i+n))=(g i ^^ t i); rw [hg i,ht i]
  have ker (k:Int) : C n f s k = sumZ n (fun j => g j && e) := by
    have cov:=affine_covariance n hn t s ht hs u b p k
    rw [conv_comm n hn t s ht hs,prod,spike_centered n u b p cen] at cov
    have eq : C n (fun i => t (u*i+b)) (fun i => s (u*i+b)) k =
        (C n g s k ^^ sumZ n (fun j => g j && e)) := by
      change sumZ n _=(sumZ n _ ^^ _)
      rw [←sum_xor]
      apply sum_congr; intro j
      change (g j && s (u*(k-j)+b))=_
      rw [sym]
      cases g j <;> cases s (k-j) <;> cases e <;> rfl
    rw [eq] at cov
    have eq2 : C n f s k=(C n g s k ^^ C n t s k) := by
      change sumZ n _=(sumZ n _ ^^ sumZ n _); rw [←sum_xor]
      apply sum_congr; intro j
      change ((g j ^^ t j) && s (k-j))=_
      cases g j <;> cases t j <;> cases s (k-j) <;> rfl
    rw [eq2,conv_comm n hn t s ht hs,prod]
    revert cov
    generalize C n g s k=a, sumZ n (fun j => g j && e)=b, (spike n (-1) k ^^ c)=v
    cases a <;> cases b <;> cases v <;> decide
  obtain ⟨d,hd⟩:=kernel_constant n hn s t f hs ht hf (-1) c _ prod ker
  refine ⟨d,?_⟩
  intro i
  have h:=hd i
  change (t (u*i+b) ^^ t i)=d at h
  revert h; generalize t (u*i+b)=a,t i=b
  cases a <;> cases b <;> cases d <;> decide

/-- The two selectors of actual odd-half binary aperiodic rows have
exactly the same affine permutations up to complementation. -/
theorem shared_affine (n : Nat) (hn : 2<n) (ho : n/2%2=1)
    (x y : Row) (hx : binary n x) (hy : binary n y) (hc : complementary n x y)
    (u b : Int) (p : AffinePerm n u b) :
    (∃ e, Signed n (agree n x y) u b e) ↔
      (∃ e, Signed n (agree n x (reflect n y)) u b e) := by
  let s:=agree n x y
  let t:=agree n x (reflect n y)
  let c:=total (fun i => s i && t i) n
  have pid (k:Int) : C n (period n s) (period n t) k=(spike n (-1) k ^^ c) := by
    rw [conv_lift]
    have h:=golay_cyclic n hn ho x y hx hy hc k
    change cyclic n s (period n t) k=(spike n ((n:Int)-1) k ^^ c) at h
    rw [h]
    congr 1
    unfold spike
    rw [show k-((n:Int)-1)=(k-(-1))-n by omega,Int.emod_sub_cancel]
  have hb : binary n (reflect n y) := by
    intro i hi; simpa [reflect,intReverse,show i≤n-1 by omega] using hy (n-1-i) (by omega)
  have hh : complementary n x (reflect n y) := by
    intro k hk hkn; rw [corr_reflect]; exact hc k hk hkn
  constructor
  · rintro ⟨e,he⟩
    have center:=(original_affine n hn ho x y hx hy hc).1 u b e p.onto he
    exact transfer n (by omega) (period n s) (period n t) (per_lift n s) (per_lift n t)
      u b p center c e pid he
  · rintro ⟨e,he⟩
    have center:=(original_affine n hn ho x (reflect n y) hx hb hh).1 u b e p.onto he
    apply transfer n (by omega) (period n t) (period n s) (per_lift n t) (per_lift n s)
      u b p center c e _ he
    intro k; rw [conv_comm n (by omega) _ _ (per_lift n t) (per_lift n s),pid]

#print axioms shared_affine

/-- In length 2m with m odd, a centered affine action takes (m−1)/2
to itself or to its reflection. Both selectors see the same choice. -/
private theorem distinguished (m : Nat) (hm : m%2=1) (u b : Int)
    (cen : (2*b)%(2*(m:Int))=(u-1)%(2*(m:Int))) :
    ∃ a:Int, (u*a+b)%(2*m)=a%(2*m) ∨ (u*a+b)%(2*m)=(-1-a)%(2*m) := by
  obtain ⟨q,hq⟩:=Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp cen)
  let v:=b-(m:Int)*q
  let a:Int:=m/2
  have ha : 2*a+1=(m:Int) := by dsimp [a]; omega
  have hu : u=2*v+1 := by dsimp [v]; rw [Int.mul_assoc] at hq; omega
  have hb : b=v+m*q := by dsimp [v]; omega
  have pos : u*a+b=a+(v+q)*m := by
    calc
      _=(2*v+1)*a+(v+m*q) := by rw [hu,←hb]
      _=a+v*(2*a+1)+q*m := by
        simp only [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one]
        rw [show 2*v*a=v*(2*a) by ac_rfl,Int.mul_comm (m:Int) q]; omega
      _=_ := by rw [ha,Int.add_mul]; omega
  let z:=v+q
  have decomp : a+z*m=(a+(z%2)*m)+(2*m)*(z/2) := by
    calc
      _=a+((z%2)+2*(z/2))*m := congrArg (fun i : Int => a+i*m) (Int.emod_add_ediv z 2).symm
      _=_ := by rw [Int.add_mul]; ac_rfl
  refine ⟨a,?_⟩
  rw [pos,show a+(v+q)*m=a+z*m by rfl,decomp,Int.add_mul_emod_self_left]
  have parity : z%2=0 ∨ z%2=1 := by omega
  rcases parity with e|e
  · left; simp [e]
  · right
    rw [e,Int.one_mul,show a+(m:Int)=(-1-a)+2*m by omega]
    simp

private theorem same_sign (m : Nat) (hm : m%2=1) (s t : Coefficients)
    (rs : ∀ i, period (2*m) s (-1-i)= !period (2*m) s i)
    (rt : ∀ i, period (2*m) t (-1-i)= !period (2*m) t i) (u b : Int)
    (cen : (2*b)%(2*m:Nat)=(u-1)%(2*m:Nat)) (e f : Bool)
    (hs : Signed (2*m) s u b e) (ht : Signed (2*m) t u b f) : e=f := by
  have cast : ((2*m:Nat):Int)=2*(m:Int) := by omega
  rw [cast] at cen
  obtain ⟨a,ha⟩:=distinguished m hm u b cen
  rw [←cast] at ha
  have p:=hs a
  have q:=ht a
  rcases ha with h|h
  · rw [peq (s:=s) h] at p
    rw [peq (s:=t) h] at q
    revert p q
    generalize period (2*m) s a=x, period (2*m) t a=y
    cases e <;> cases f <;> cases x <;> cases y <;> decide
  · rw [peq (s:=s) h,rs] at p
    rw [peq (s:=t) h,rt] at q
    revert p q
    generalize period (2*m) s a=x, period (2*m) t a=y
    cases e <;> cases f <;> cases x <;> cases y <;> decide

/-- The same affine map acts with the same sign on both selectors,
from binary coefficients and all nonzero ordinary autocorrelations. -/
theorem shared_signed_affine (m : Nat) (hm : 1<m) (ho : m%2=1)
    (x y : Row) (hx : binary (2*m) x) (hy : binary (2*m) y)
    (hc : complementary (2*m) x y) (u b : Int) (p : AffinePerm (2*m) u b) (e : Bool) :
    Signed (2*m) (agree (2*m) x y) u b e ↔
      Signed (2*m) (agree (2*m) x (reflect (2*m) y)) u b e := by
  have hn : 2<2*m := by omega
  have hp : (2*m)/2%2=1 := by omega
  have hb : binary (2*m) (reflect (2*m) y) := by
    intro i hi; simpa [reflect,intReverse,show i≤2*m-1 by omega] using hy (2*m-1-i) (by omega)
  have hh : complementary (2*m) x (reflect (2*m) y) := by
    intro k hk hkn; rw [corr_reflect]; exact hc k hk hkn
  have ms:=actual_mirror (2*m) hn x y hx hy hc
  have mt:=actual_mirror (2*m) hn x _ hx hb hh
  have shared:=shared_affine (2*m) hn hp x y hx hy hc u b p
  constructor
  · intro h
    obtain ⟨f,hf⟩:=shared.mp ⟨e,h⟩
    have center:=(original_affine (2*m) hn hp x y hx hy hc).1 u b e p.onto h
    have eq:=same_sign m ho _ _ ms mt u b center e f h hf
    simpa only [eq] using hf
  · intro h
    obtain ⟨f,hf⟩:=shared.mpr ⟨e,h⟩
    have center:=(original_affine (2*m) hn hp x y hx hy hc).1 u b f p.onto hf
    have eq:=same_sign m ho _ _ ms mt u b center f e hf h
    simpa only [eq] using hf

#print axioms shared_signed_affine
end OddAffineSymmetry
