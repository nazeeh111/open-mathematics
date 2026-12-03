import OddAffineSymmetry

namespace FixedFoldObstruction
open Golay GolaySelector FromGolay OddAffineSymmetry

def mono (a : Nat) : Coefficients := fun i => decide (i=a)

private theorem zero_mul (f : Coefficients) (k : Nat) : mul (fun _=>false) f k=false := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [mul,tail] using ih

private theorem mono_mul (a k : Nat) (f : Coefficients) :
    mul (mono a) f k=(if a≤k then f (k-a) else false) := by
  induction a generalizing k with
  | zero =>
    have t : tail (mono 0)=fun _=>false := by funext j; simp [tail,mono]
    cases k <;> simp [mul,mono,t,zero_mul]
  | succ a ih =>
    have t : tail (mono (a+1))=mono a := by funext j; simp [tail,mono]
    cases k with
    | zero => simp [mul,mono]
    | succ k =>
      rw [mul,t,ih]
      simp [mono]

private theorem mono_norm (w a : Nat) (h : a≤w) (k : Nat) :
    mul (mono a) (reverse w (mono a)) k=mono w k := by
  rw [mono_mul]
  simp only [reverse,mono]
  split
  · split <;> simp_all <;> omega
  · simp_all; omega

private theorem least_true (f : Coefficients) (k : Nat) (h : f k=true) :
    ∃ a, f a=true ∧ ∀ j, j<a → f j=false := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : ∃ j, j<k ∧ f j=true
    · obtain ⟨j,hj,he⟩:=e; exact ih j hj he
    · refine ⟨k,h,fun j hj => ?_⟩
      cases q : f j
      · rfl
      · exact False.elim (e ⟨j,hj,q⟩)

private theorem first_product (a b : Nat) (f g : Coefficients)
    (hf : f a=true) (hg : g b=true)
    (lf : ∀ i, i<a → f i=false) (lg : ∀ i, i<b → g i=false) :
    mul f g (a+b)=true := by
  have base (f : Coefficients) (hf : f 0=true) : mul f g b=true := by
    have under (k:Nat) (h : k<b) (f : Coefficients) : mul f g k=false := by
      induction k generalizing f with
      | zero => simp [mul,lg 0 h]
      | succ k ih => simp [mul,lg (k+1) h,ih (by omega)]
    cases b with
    | zero => simp [mul,hf,hg]
    | succ b => simp [mul,hf,hg,under b (by omega)]
  induction a generalizing f with
  | zero => simpa using base f hf
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,mul,lf 0 (by omega),Bool.false_and,Bool.false_xor]
    exact ih (tail f) hf (fun j hj => lf (j+1) (by omega))

/-- Over binary coefficients the product of a nonempty bounded mask and
its width-w reversal has a nonzero coefficient. -/
theorem norm_not_zero (w : Nat) (f : Coefficients) (i : Nat) (hi : i≤w) (h : f i=true) :
    ∃ k, mul f (reverse w f) k=true := by
  obtain ⟨a,ha,la⟩:=least_true f i h
  have r : reverse w f (w-i)=true := by simp [reverse,show w-(w-i)=i by omega,h]
  obtain ⟨b,hb,lb⟩:=least_true (reverse w f) (w-i) r
  exact ⟨a+b,first_product a b f _ ha hb la lb⟩

/-- A singleton contributes the whole central coefficient of an odd
sparse parity norm. The other sparse support is empty across the width. -/
theorem singleton_norm (w a : Nat) (ha : a≤w) (u v : Coefficients) (hu : u=mono a)
    (norm : ∀ k, (mul u (reverse w u) k ^^ mul v (reverse w v) k)=mono w k) :
    ∀ i, i≤w → v i=false := by
  subst u
  intro i hi
  cases h : v i with
  | false => rfl
  | true =>
    obtain ⟨k,hk⟩:=norm_not_zero w v i hi h
    have q:=norm k
    rw [mono_norm w a ha k,hk] at q
    cases e : mono w k <;> simp [e] at q

private theorem mirrored (n : Nat) (hn : 1<n) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y) (i : Nat) (hi : i<n) :
    agree n x y (n-1-i)= !agree n x y i := by
  have hm:=mirror_agreement n hn x y hx hy hc i hi
  by_cases h : x i=y i
  · simp [agree,hi,show n-1-i<n by omega,h,hm.mp h]
  · have q : x (n-1-i)=y (n-1-i) := by omega
    simp [agree,hi,show n-1-i<n by omega,h,q]

private theorem reflected_binary (n : Nat) (y : Row) (hy : binary n y) :
    binary n (reflect n y) := by
  intro i hi; simpa [reflect,intReverse,show i≤n-1 by omega] using hy (n-1-i) (by omega)

private theorem reflected_pair (n : Nat) (x y : Row) (h : complementary n x y) :
    complementary n x (reflect n y) := by
  intro k hk hkn; rw [corr_reflect]; exact h k hk hkn

def onlyS (s t : Coefficients) := fun i => s i && !t i
def both (s t : Coefficients) := fun i => s i && t i

/-- The two disjoint selector parts satisfy the ordinary sparse parity
norm, directly from the original integer aperiodic pair. -/
theorem actual_sparse_norm (n : Nat) (hn : 1<n) (ho : n/2%2=1) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y) :
    let s:=agree n x y
    let t:=agree n x (reflect n y)
    let u:=onlyS s t
    let v:=both s t
    ∀ k, (mul u (reverse (n-1) u) k ^^ mul v (reverse (n-1) v) k)=mono (n-1) k := by
  let s:=agree n x y
  let t:=agree n x (reflect n y)
  let u:=onlyS s t
  let v:=both s t
  have ms:=mirrored n hn x y hx hy hc
  have mt:=mirrored n hn x _ hx (reflected_binary n y hy) (reflected_pair n x y hc)
  have ub : add u v=s := by
    funext i; change (s i && !t i ^^ s i && t i)=s i
    cases s i <;> cases t i <;> rfl
  have tb : add v (reverse (n-1) u)=t := by
    funext i
    by_cases hi:i<n
    · have a : s (n-1-i)= !s i := ms i hi
      have b : t (n-1-i)= !t i := mt i hi
      simp only [add,reverse,if_pos (show i≤n-1 by omega),u,v,onlyS,both,a,b]
      cases s i <;> cases t i <;> rfl
    · simp [add,u,v,onlyS,both,s,t,agree,hi,reverse,show ¬i≤n-1 by omega]
  have mirror : add (add u v) (reverse (n-1) (add u v))=unitRow n := by
    rw [ub]; funext i
    by_cases hi:i<n
    · have a : s (n-1-i)= !s i := ms i hi
      simp [unitRow,hi,add,reverse,show i≤n-1 by omega,a]
    · simp [s,add,unitRow,agree,hi,reverse,show ¬i≤n-1 by omega]
  change ∀ k, (mul u (reverse (n-1) u) k ^^ mul v (reverse (n-1) v) k)=mono (n-1) k
  intro k
  rw [←selector_identity _ u v _ mirror,ub,tb]
  have h:=from_golay n hn x y hx hy hc k
  have p : parity ((n/2:Nat):Int)=true := by simp [parity]; omega
  change (mul s t k ^^ mul (unitRow n) v k)=_ at h
  by_cases e:k=n-1 <;> simpa [e,p,mono] using h

#print axioms actual_sparse_norm

private theorem singleton_forbidden (n : Nat) (hn : 3<n) (s t : Coefficients)
    (ms : ∀ i, i<n → s (n-1-i)= !s i)
    (norm : ∀ k, (mul (onlyS s t) (reverse (n-1) (onlyS s t)) k ^^
      mul (both s t) (reverse (n-1) (both s t)) k)=mono (n-1) k)
    (a : Nat) (ha : a<n) :
    ¬ (onlyS s t=mono a ∨ both s t=mono a) := by
  intro one
  have all : ∀ i, i<n → i≠a → s i=false := by
    rcases one with h|h
    · have z:=singleton_norm (n-1) a (by omega) _ _ h norm
      intro i hi ne
      have x:=congrFun h i
      have y:=z i (by omega)
      simp only [mono,decide_eq_false ne] at x
      unfold onlyS at x; unfold both at y
      cases p:s i <;> cases q:t i <;> simp_all
    · have z:=singleton_norm (n-1) a (by omega) _ _ h
          (fun k => (Bool.xor_comm _ _).trans (norm k))
      intro i hi ne
      have x:=congrFun h i
      have y:=z i (by omega)
      simp only [mono,decide_eq_false ne] at x
      unfold both at x; unfold onlyS at y
      cases p:s i <;> cases q:t i <;> simp_all
  have block (i:Nat) (hi:i<n) (ne:i≠a) (nr:n-1-i≠a) : False := by
    have p:=ms i hi
    rw [all i hi ne,all (n-1-i) (by omega) nr] at p
    contradiction
  by_cases h:a=0 ∨ a=n-1
  · exact block 1 (by omega) (by omega) (by omega)
  · exact block 0 (by omega) (by omega) (by omega)

/-- No actual odd-half pair can have a singleton in either disjoint
subpartition of a normalized or unnormalized agreement selector. -/
theorem actual_no_singleton (n : Nat) (hn : 3<n) (ho : n/2%2=1) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y) (a : Nat) (ha : a<n) :
    let s:=agree n x y
    let t:=agree n x (reflect n y)
    ¬(onlyS s t=mono a ∨ both s t=mono a) :=
  singleton_forbidden n hn _ _ (mirrored n (by omega) x y hx hy hc)
    (actual_sparse_norm n (by omega) ho x y hx hy hc) a ha

private theorem mul_right (f g : Coefficients) (n : Nat) :
    mul f g (n+1)= ((f (n+1) && g 0) ^^ mul f (tail g) n) := by
  induction n generalizing f with
  | zero => exact Bool.xor_comm _ _
  | succ n ih =>
    rw [mul,ih (tail f),mul]
    change ((f 0 && g (n+2)) ^^ ((f (n+2) && g 0) ^^ mul (tail f) (tail g) n))=_
    simp only [tail,←Bool.xor_assoc]
    rw [Bool.xor_comm (f 0 && g (n+2))]

private theorem square_step (s : Coefficients) (k : Nat) :
    mul s s (k+2)=mul (tail s) (tail s) k := by
  rw [mul,mul_right]
  change ((s 0 && s (k+2)) ^^ ((s (k+2) && s 0) ^^ _))=_
  cases s 0 <;> cases s (k+2) <;> simp

private theorem square_even (s : Coefficients) (i : Nat) : mul s s (2*i)=s i := by
  induction i generalizing s with
  | zero => simp [mul]
  | succ i ih =>
    rw [show 2*(i+1)=2*i+2 by omega,square_step,ih]
    rfl

private theorem square_odd (s : Coefficients) (i : Nat) : mul s s (2*i+1)=false := by
  induction i generalizing s with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,mul,tail]
    cases s 0 <;> cases s 1 <;> rfl
  | succ i ih =>
    rw [show 2*(i+1)+1=(2*i+1)+2 by omega,square_step,ih]

private theorem total_xor (a b : Nat → Bool) (n : Nat) :
    total (fun i => a i ^^ b i) n=(total a n ^^ total b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total,ih]
    cases total a n <;> cases total b n <;> cases a n <;> cases b n <;> rfl

private theorem total_congr {a b : Nat → Bool} (n : Nat) (h : ∀ i, i<n → a i=b i) :
    total a n=total b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,ih (fun i hi => h i (by omega)),h n (by omega)]

private theorem cyclic_xor (n : Nat) (s : Coefficients) (t w : Int → Bool) (k : Int) :
    cyclic n s (fun j=> t j ^^ w j) k=(cyclic n s t k ^^ cyclic n s w k) := by
  rw [cyclic,cyclic,cyclic,←total_xor]
  apply total_congr; intro i _
  cases s i <;> cases t (k-i) <;> cases w (k-i) <;> rfl

private theorem sum_split (f : Nat → Bool) (a b : Nat) :
    total f (a+b)=(total f a ^^ total (fun j => f (j+a)) b) := by
  induction b with
  | zero => simp [total]
  | succ b ih =>
    rw [show a+(b+1)=(a+b)+1 by omega,total,ih,total,Bool.xor_assoc,Nat.add_comm b a]

private theorem total_one (n a : Nat) (f : Nat → Bool) :
    total (fun j => if j=a then f j else false) n=(if a<n then f a else false) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    by_cases e:n=a
    · subst a; simp
    · by_cases lo:a<n <;> simp [lo,e,show (a<n+1)↔a<n by omega]

private theorem collapse (m : Nat) (s : Coefficients) (w : Int → Bool)
    (rep : ∀ j, w (j+m)=w j) (k : Int) :
    cyclic (2*m) s w k=total (fun i : Nat => (s i ^^ s (i+m)) && w (k-i)) m := by
  unfold cyclic
  rw [show 2*m=m+m by omega,sum_split,←total_xor]
  apply total_congr; intro i _
  have r:=rep (k-(i+m:Nat))
  rw [show k-((i+m:Nat):Int)+(m:Int)=k-i by omega] at r
  rw [←r]
  cases s i <;> cases s (i+m) <;> cases w (k-i) <;> rfl

#print axioms actual_no_singleton

private def W (n : Nat) (s t : Coefficients) (i : Int) :=
  period n s i ^^ period n t i

def SameFold (m : Nat) (s t : Coefficients) :=
  ∀ i, i<m → (s i ^^ s (i+m))=(t i ^^ t (i+m))

private theorem w_repeat (m : Nat) (hm : 0<m) (s t : Coefficients)
    (common : SameFold m s t) (i : Int) :
    W (2*m) s t (i+m)=W (2*m) s t i := by
  let n:=2*m
  let r:Nat:=(i%(n:Int)).toNat
  have h0:=Int.emod_nonneg i (by dsimp [n]; omega : (n:Int)≠0)
  have h1:=Int.emod_lt_of_pos i (by dsimp [n]; omega : (0:Int)<n)
  have hr : r<n := by dsimp [r]; omega
  have eq : i%(n:Int)=(r:Int) := by dsimp [r]; omega
  have add : (i+m)%(n:Int)=(r+m)%(n:Int) := by rw [←eq,Int.emod_add_emod]
  change (s ((i+m)%(n:Int)).toNat ^^ t ((i+m)%(n:Int)).toNat)=(s r ^^ t r)
  rw [add]
  by_cases h:r<m
  · have r1 : (r:Int)+m<n := by dsimp [n]; omega
    rw [Int.emod_eq_of_lt (by omega) r1]
    have h2:=common r h
    rw [show ((r:Int)+m).toNat=r+m by omega]
    revert h2
    generalize s r=a,s (r+m)=b,t r=c,t (r+m)=d
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  · have diff : ((r:Int)+m)%(n:Int)=r-m := by
      rw [show (r:Int)+m=((r:Int)-m)+n by dsimp [n]; omega,←Int.emod_eq_add_self_emod,
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [diff,show ((r:Int)-m).toNat=r-m by omega]
    have h2:=common (r-m) (by dsimp [n] at hr; omega)
    rw [show r-m+m=r by omega] at h2
    revert h2
    generalize s (r-m)=a,s r=b,t (r-m)=c,t r=d
    cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem square_cyclic_even (m i : Nat) (hi : i<m) (s : Coefficients)
    (cap : ∀ j, 2*m≤j → s j=false) :
    cyclic (2*m) s (period (2*m) s) (2*i:Nat)=(s i ^^ s (i+m)) := by
  rw [fold_product _ _ (by omega) _ _ cap cap,show 2*i+2*m=2*(i+m) by omega,
    square_even,square_even]

private theorem square_cyclic_odd (m k : Nat) (hk : k<2*m) (odd : k%2=1) (s : Coefficients)
    (cap : ∀ j, 2*m≤j → s j=false) :
    cyclic (2*m) s (period (2*m) s) k=false := by
  rw [fold_product _ _ hk _ _ cap cap,show k=2*(k/2)+1 by omega,
    show 2*(k/2)+1+2*m=2*(k/2+m)+1 by omega,square_odd,square_odd]
  rfl

private theorem spike_nat (n k : Nat) (hk:k<n) :
    spike n ((n:Int)-1) k=decide (k=n-1) := by
  unfold spike
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,←Int.emod_eq_emod_iff_emod_sub_eq_zero,
    Int.emod_eq_of_lt (by omega : 0≤(k:Int)) (by omega : (k:Int)<n),
    Int.emod_eq_of_lt (by omega : 0≤(n:Int)-1) (by omega : (n:Int)-1<n)]
  omega

private theorem cyclic_xor_eq (n : Nat) (s t : Coefficients) (k : Int) :
    cyclic n s (period n t) k=
      (cyclic n s (period n s) k ^^ cyclic n s (W n s t) k) := by
  rw [←cyclic_xor]
  apply total_congr; intro i _
  simp [W]

private theorem repeat_product (m : Nat) (s : Coefficients) (w : Int → Bool)
    (rep : ∀ j, w (j+m)=w j) (k : Int) :
    cyclic (2*m) s w (k+m)=cyclic (2*m) s w k := by
  apply total_congr; intro i _
  rw [show k+(m:Int)-i=(k-i)+m by omega,rep]

/-- A fixed odd fold is the central monomial, by comparing opposite
coefficients of the cyclic product. -/
theorem fixed_fold_center (m : Nat) (hm : m%2=1) (s t : Coefficients)
    (cap : ∀ j, 2*m≤j → s j=false) (common : SameFold m s t) (c : Bool)
    (prod : ∀ k, cyclic (2*m) s (period (2*m) t) k=(spike (2*m) ((2*m:Nat)-1:Int) k ^^ c))
    (i : Nat) (hi:i<m) : (s i ^^ s (i+m))=mono (m/2) i := by
  let w:=W (2*m) s t
  have rep:=w_repeat m (by omega) s t common
  have per:=repeat_product m s w rep
  have coeff (k:Nat) (hk:k<2*m) :
      (cyclic (2*m) s (period (2*m) s) k ^^ cyclic (2*m) s w k)=(decide (k=2*m-1) ^^ c) := by
    rw [←cyclic_xor_eq,prod,spike_nat _ _ hk]
  have even:=coeff (2*i) (by omega)
  rw [square_cyclic_even m i hi s cap,decide_eq_false (by omega : 2*i≠2*m-1),
    Bool.false_xor] at even
  by_cases h:2*i<m
  · have odd:=coeff (2*i+m) (by omega)
    rw [square_cyclic_odd _ _ (by omega) (by omega) s cap,Bool.false_xor] at odd
    rw [show ((2*i+m:Nat):Int)=((2*i:Nat):Int)+m by omega,per] at odd
    rw [odd] at even
    have eq : (2*i+m=2*m-1)↔i=m/2 := by omega
    simp only [eq] at even
    change (s i ^^ s (i+m))=decide (i=m/2)
    revert even; generalize (s i ^^ s (i+m))=a, decide (i=m/2)=b
    cases a <;> cases b <;> cases c <;> decide
  · have odd:=coeff (2*i-m) (by omega)
    rw [square_cyclic_odd _ _ (by omega) (by omega) s cap,Bool.false_xor,
      decide_eq_false (by omega : 2*i-m≠2*m-1),Bool.false_xor] at odd
    have p:=per (2*i-m:Nat)
    rw [show ((2*i-m:Nat):Int)+(m:Int)=((2*i:Nat):Int) by omega,odd] at p
    rw [p] at even
    simp only [mono,decide_eq_false (by omega : i≠m/2)]
    revert even; generalize (s i ^^ s (i+m))=a
    cases a <;> cases c <;> decide

#print axioms fixed_fold_center

private theorem square_fixed (m k : Nat) (hm : m%2=1) (hk:k<2*m) (s : Coefficients)
    (cap : ∀ j, 2*m≤j → s j=false)
    (fold : ∀ i, i<m → (s i ^^ s (i+m))=mono (m/2) i) :
    cyclic (2*m) s (period (2*m) s) k=decide (k=2*(m/2)) := by
  by_cases even : k%2=0
  · let i:=k/2
    have eq:k=2*i := by dsimp [i]; omega
    rw [eq,square_cyclic_even m i (by omega) s cap,fold i (by omega)]
    simp [mono]; omega
  · rw [square_cyclic_odd m k hk (by omega) s cap,
      decide_eq_false (by omega : k≠2*(m/2))]

private theorem fixed_word (m : Nat) (hm : 1<m) (odd : m%2=1) (s t : Coefficients)
    (cap : ∀ j, 2*m≤j → s j=false) (common : SameFold m s t) (c : Bool)
    (prod : ∀ k, cyclic (2*m) s (period (2*m) t) k=(spike (2*m) ((2*m:Nat)-1:Int) k ^^ c))
    (j : Nat) (hj:j<m) : W (2*m) s t j=(c ^^ decide (j=m/2)) := by
  let a:=m/2
  have fold:=fixed_fold_center m odd s t cap common c prod
  have rep:=w_repeat m (by omega) s t common
  have t1:=collapse m s (W (2*m) s t) rep ((j+a):Nat)
  have t2 : total (fun i : Nat => (s i ^^ s (i+m)) && W (2*m) s t (((j+a:Nat):Int)-i)) m
      =W (2*m) s t j := by
    apply Eq.trans (b:=total (fun i : Nat => if i=a then W (2*m) s t (((j+a:Nat):Int)-i) else false) m)
    · apply total_congr; intro i hi; rw [fold i hi]
      by_cases h:i=a <;> simp [mono,a] at h ⊢ <;> simp [h]
    · rw [total_one,if_pos (show a<m by dsimp [a];omega),show ((j+a:Nat):Int)-a=j by omega]
  have h:=prod (j+a:Nat)
  rw [cyclic_xor_eq,square_fixed m (j+a) odd (by dsimp [a];omega) s cap fold,t1,t2,
    spike_nat _ _ (by dsimp [a];omega),decide_eq_false (by dsimp[a];omega : j+a≠2*m-1),
    Bool.false_xor] at h
  have eq : (j+a=2*(m/2))↔j=m/2 := by dsimp[a];omega
  simp only [eq] at h
  revert h; generalize decide (j=m/2)=v,W (2*m) s t j=w
  cases v <;> cases w <;> cases c <;> decide

private theorem bounded_W (m : Nat) (s t : Coefficients) (i : Nat) (hi : i<2*m) :
    W (2*m) s t i=(s i ^^ t i) := by
  unfold W period
  rw [Int.emod_eq_of_lt (by omega : 0≤(i:Int)) (by omega : (i:Int)<(2*m:Nat))]
  rfl

private theorem two_positions (m : Nat) (hm : 1<m) (odd : m%2=1) (s t : Coefficients)
    (cap : ∀ j, 2*m≤j → s j=false) (common : SameFold m s t) (c : Bool)
    (prod : ∀ k, cyclic (2*m) s (period (2*m) t) k=(spike (2*m) ((2*m:Nat)-1:Int) k ^^ c))
    (i : Nat) (hi:i<2*m) :
    (s i ^^ t i)=(c ^^ decide (i=m/2 ∨ i=m/2+m)) := by
  rw [←bounded_W m s t i hi]
  by_cases lo:i<m
  · rw [fixed_word m hm odd s t cap common c prod i lo]
    simp [show i≠m/2+m by omega]
  · have h:=w_repeat m (by omega) s t common (i-m:Nat)
    rw [show ((i-m:Nat):Int)+m=i by omega,
      fixed_word m hm odd s t cap common c prod (i-m) (by omega)] at h
    rw [h]
    simp [show (i-m=m/2)↔i=m/2+m by omega,show i≠m/2 by omega]

private theorem one_part (m : Nat) (hm : 1<m) (odd : m%2=1) (s t : Coefficients)
    (cap : ∀ j, 2*m≤j → s j=false) (mir : ∀ i, i<2*m → s (2*m-1-i)= !s i)
    (c : Bool) (pattern : ∀ i, i<2*m → (s i ^^ t i)=(c ^^ decide (i=m/2 ∨ i=m/2+m))) :
    ∃ a, a<2*m ∧ (onlyS s t=mono a ∨ both s t=mono a) := by
  let a:=m/2
  let b:=a+m
  have h1:a<2*m := by dsimp[a];omega
  have h2:b<2*m := by dsimp[b,a];omega
  have diff:a≠b := by dsimp[b];omega
  have r:=mir a h1
  rw [show 2*m-1-a=b by dsimp[a,b];omega] at r
  let mask:=fun i=>s i && decide (i=a ∨ i=b)
  have choose : ∃ q, q<2*m ∧ mask=mono q := by
    cases h:s a with
    | true =>
      refine ⟨a,h1,?_⟩
      funext i
      by_cases x:i=a
      · subst i; simp [mask,mono,h]
      · by_cases y:i=b
        · subst i; simp [mask,mono,r,h,x]
        · simp [mask,mono,x,y]
    | false =>
      refine ⟨b,h2,?_⟩
      funext i
      by_cases x:i=a
      · subst i; simp [mask,mono,h,diff]
      · by_cases y:i=b
        · subst i; simp [mask,mono,r,h]
        · simp [mask,mono,x,y]
  obtain ⟨q,hq,eq⟩:=choose
  refine ⟨q,hq,?_⟩
  rw [←eq]
  cases h:c with
  | false =>
    left; funext i
    by_cases hi:i<2*m
    · have z:=pattern i hi
      rw [h,Bool.false_xor] at z
      change (s i && !t i)=(s i && decide (i=a ∨ i=b))
      change (s i ^^ t i)=decide (i=a ∨ i=b) at z
      rw [←z]; cases s i <;> cases t i <;> rfl
    · simp [onlyS,mask,cap i (by omega)]
  | true =>
    right; funext i
    by_cases hi:i<2*m
    · have z:=pattern i hi
      rw [h] at z
      change (s i && t i)=(s i && decide (i=a ∨ i=b))
      change (s i ^^ t i)=(true ^^ decide (i=a ∨ i=b)) at z
      revert z; generalize s i=x,t i=y,decide (i=a ∨ i=b)=v
      cases x <;> cases y <;> cases v <;> decide
    · simp [both,mask,cap i (by omega)]

/-- Odd-half fixed folds cannot arise from any two original binary
aperiodic complementary rows. No input normalization is required. -/
theorem actual_folds_different (m : Nat) (hm : 1<m) (odd : m%2=1) (x y : Row)
    (hx : binary (2*m) x) (hy : binary (2*m) y) (hc : complementary (2*m) x y) :
    ¬ SameFold m (agree (2*m) x y) (agree (2*m) x (reflect (2*m) y)) := by
  let s:=agree (2*m) x y
  let t:=agree (2*m) x (reflect (2*m) y)
  let c:=total (fun j=>s j && t j) (2*m)
  have cap : ∀ j, 2*m≤j → s j=false := by intro j hj; simp [s,agree,show ¬j<2*m by omega]
  have prod:=golay_cyclic (2*m) (by omega) (by omega : 2*m/2%2=1) x y hx hy hc
  change ∀ k, cyclic (2*m) s (period (2*m) t) k=(spike (2*m) ((2*m:Nat)-1:Int) k ^^ c) at prod
  intro common
  have pat:=two_positions m hm odd s t cap common c prod
  obtain ⟨a,ha,one⟩:=one_part m hm odd s t cap (mirrored (2*m) (by omega) x y hx hy hc) c pat
  exact actual_no_singleton (2*m) (by omega) (by omega) x y hx hy hc a ha one

#print axioms actual_folds_different

private theorem bits_of_product (x z a b c d : Int)
    (hx : x=1 ∨ x= -1) (hz : z=1 ∨ z= -1) (ha : a=1 ∨ a= -1)
    (hb : b=1 ∨ b= -1) (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1)
    (eq:a*b=c*d) :
    (decide (x=a) ^^ decide (z=b))=(decide (x=d) ^^ decide (z=c)) := by
  rcases hx with rfl|rfl <;> rcases hz with rfl|rfl <;>
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> revert eq <;> decide

/-- The antipodal product word of an individual row differs from its
reversal, for every partner and all odd half-lengths m>1. -/
theorem antipodal_asymmetry (m : Nat) (hm : 1<m) (odd : m%2=1) (x y : Row)
    (hx : binary (2*m) x) (hy : binary (2*m) y) (hc : complementary (2*m) x y) :
    ∃ i, i<m ∧ y i*y (i+m)≠y (m-1-i)*y (m-1-i+m) := by
  apply Classical.byContradiction
  intro no
  apply actual_folds_different m hm odd x y hx hy hc
  intro i hi
  have eq : y i*y (i+m)=y (m-1-i)*y (m-1-i+m) := by
    apply Classical.byContradiction; intro bad; exact no ⟨i,hi,bad⟩
  have e:=bits_of_product _ _ _ _ _ _ (hx i (by omega)) (hx (i+m) (by omega))
    (hy i (by omega)) (hy (i+m) (by omega)) (hy (m-1-i) (by omega))
    (hy (m-1-i+m) (by omega)) eq
  simpa only [agree,show i<2*m by omega,show i+m<2*m by omega, true_and,reflect,intReverse,
    if_pos (show i≤2*m-1 by omega),if_pos (show i+m≤2*m-1 by omega),
    show 2*m-1-i=m-1-i+m by omega,show 2*m-1-(i+m)=m-1-i by omega] using e

theorem both_antipodal_asymmetric (m : Nat) (hm : 1<m) (odd : m%2=1) (x y : Row)
    (hx : binary (2*m) x) (hy : binary (2*m) y) (hc : complementary (2*m) x y) :
    (∃ i, i<m ∧ x i*x (i+m)≠x (m-1-i)*x (m-1-i+m)) ∧
    (∃ j, j<m ∧ y j*y (j+m)≠y (m-1-j)*y (m-1-j+m)) := by
  have flip : complementary (2*m) y x := by
    intro k hk hkn; rw [Int.add_comm]; exact hc k hk hkn
  exact ⟨antipodal_asymmetry m hm odd y x hy hx flip,antipodal_asymmetry m hm odd x y hx hy hc⟩

#print axioms both_antipodal_asymmetric
end FixedFoldObstruction
