import Std

namespace FoldMiddle

/-- XOR over indices 1 through n. -/
def sigma : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n+1, f => sigma n f ^^ f (n+1)

theorem congr_s (n : Nat) (f g : Nat → Bool)
    (h : ∀ i, 0<i → i≤n → f i=g i) : sigma n f=sigma n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sigma,sigma,ih (by intro i hp hb; exact h i hp (by omega)),h _ (by omega) (by omega)]

theorem sx (n : Nat) (f g : Nat → Bool) :
    sigma n (fun i => f i ^^ g i) = (sigma n f ^^ sigma n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sigma,ih]
    cases sigma n f <;> cases sigma n g <;> cases f (n+1) <;> cases g (n+1) <;> rfl

theorem sf (n : Nat) : sigma n (fun _ => false) = false := by
  induction n <;> simp_all [sigma]

private theorem sa (n : Nat) (b : Bool) (f : Nat → Bool) :
    sigma n (fun i => b && f i) = (b && sigma n f) := by
  cases b <;> simp [sf]

private theorem swap (m n : Nat) (f : Nat → Nat → Bool) :
    sigma m (fun i => sigma n (f i)) = sigma n (fun j => sigma m (fun i => f i j)) := by
  induction m with
  | zero => simp [sigma,sf]
  | succ m ih => simp only [sigma,ih,sx]

private theorem single (n a : Nat) :
    sigma n (fun i => decide (i=a)) = decide (0<a ∧ a≤n) := by
  induction n with
  | zero =>
    have : ¬(0<a ∧ a≤0) := by omega
    simp only [sigma,decide_eq_false this]
  | succ n ih =>
    rw [sigma,ih]
    by_cases e : n+1=a
    · subst a; simp
    · have equiv : (0<a ∧ a≤n+1) ↔ (0<a ∧ a≤n) := by omega
      simp [e,equiv]

private theorem weightedSingle (n a : Nat) (f : Nat → Bool) :
    sigma n (fun i => f i && decide (i=a)) = (f a && decide (0<a ∧ a≤n)) := by
  have replace := congr_s n (fun i => f i && decide (i=a))
    (fun i => f a && decide (i=a)) (by
      intro i _ _
      by_cases h : i=a <;> simp [h])
  rw [replace,sa,single]

/-- For noncentral symmetric basis columns z^i+z^(-i) and z^j+z^(-j)
in the cyclic ring of odd order 2m+1, their product is the sum of the
two basis columns indexed by the folded sum and absolute difference.
Index zero contributes zero (1+1). -/
def basis (m i j k : Nat) : Bool :=
  decide (k = if i+j≤m then i+j else 2*m+1-(i+j)) ^^
  decide (k = (i-j)+(j-i))

theorem basis_is_cyclic_convolution (m i j k : Nat) ( _hi : 0<i) (_hj : 0<j)
    (hk : 0<k) (ib : i≤m) (jb : j≤m) (kb : k≤m) :
    basis m i j k =
    ((decide (i+j=k) ^^ decide (i+j+k=2*m+1)) ^^
     (decide (i=j+k) ^^ decide (j=i+k))) := by
  have hadd : decide (k = if i+j≤m then i+j else 2*m+1-(i+j)) =
      (decide (i+j=k) ^^ decide (i+j+k=2*m+1)) := by
    split
    · have h : ¬i+j+k=2*m+1 := by omega
      simp [h,eq_comm]
    · have h : ¬i+j=k := by omega
      have he : (k=2*m+1-(i+j)) ↔ (i+j+k=2*m+1) := by omega
      simp [h,he]
  have hsub : decide (k=(i-j)+(j-i)) =
      (decide (i=j+k) ^^ decide (j=i+k)) := by
    by_cases h : i≤j
    · have h1 : ¬i=j+k := by omega
      have he : (k=(i-j)+(j-i)) ↔ (j=i+k) := by omega
      simp [h1,he]
    · have h1 : ¬j=i+k := by omega
      have he : (k=(i-j)+(j-i)) ↔ (i=j+k) := by omega
      simp [h1,he]
  simp only [basis,hadd,hsub]

private theorem basisSum (m i j : Nat) (hi : 0<i) (hj : 0<j) (ib : i≤m) (jb : j≤m) :
    sigma m (basis m i j)=decide (i=j) := by
  unfold basis
  rw [sx,single,single]
  have hs : 0<(if i+j≤m then i+j else 2*m+1-(i+j)) ∧
      (if i+j≤m then i+j else 2*m+1-(i+j))≤m := by split <;> omega
  by_cases e : i=j
  · subst j; simp [hs]
  · have hd : 0<(i-j)+(j-i) ∧ (i-j)+(j-i)≤m := by omega
    simp [hs,hd,e]

/-- The coefficient at k of the cyclic product of two centered symmetric
binary vectors whose constant coefficients are one. -/
def productCoeff (m : Nat) (c q : Nat → Bool) (k : Nat) : Bool :=
  (c k ^^ q k) ^^ sigma m (fun i => sigma m (fun j =>
    (c i && q j) && basis m i j k))

theorem halfProduct (m : Nat) (c q : Nat → Bool) :
    sigma m (productCoeff m c q) = sigma m (fun i => (c i ^^ q i) ^^ (c i && q i)) := by
  unfold productCoeff
  simp only [sx]
  congr 1
  rw [swap]
  apply congr_s
  intro i hi ib
  rw [swap]
  have h := congr_s m (fun j => sigma m (fun k => (c i && q j) && basis m i j k))
    (fun j => (c i && q j) && decide (j=i)) (by
      intro j hj jb
      change sigma m (fun k => (c i && q j) && basis m i j k) = ((c i && q j) && decide (j=i))
      rw [sa,basisSum m i j hi hj ib jb]
      by_cases e : i=j
      · subst j; simp
      · have ne : ¬j=i := fun h => e h.symm
        simp [e,ne])
  rw [h,weightedSingle]
  simp [hi,ib]

/-- The off-origin coefficients of the centered fold. Reflection in width
4m+2 pairs i with 4m+1-i. -/
def centered (m : Nat) (s : Nat → Bool) (k : Nat) : Bool :=
  !(s (m-k) ^^ s (m+k))

theorem centered_is_fold (m : Nat) (s : Nat → Bool)
    (mirror : ∀ i, i≤4*m+1 → s (4*m+1-i) = !s i)
    (k : Nat) (hk : k≤m) :
    centered m s k = (s (m+k) ^^ s ((2*m+1)+(m+k))) := by
  have hi : m-k ≤ 4*m+1 := by omega
  have he : (2*m+1)+(m+k) = 4*m+1-(m-k) := by omega
  simp only [centered,he,mirror _ hi]
  cases s (m-k) <;> cases s (m+k) <;> rfl

/-- Coefficient 2m of ST+J(S∩T), pairing each index m-k with m+k.
The central k=0 product occurs twice and cancels. -/
def middleCoeff (m : Nat) (s t : Nat → Bool) : Bool :=
  sigma m (fun k =>
    ((s (m-k) && t (m+k)) ^^ (s (m+k) && t (m-k))) ^^
    ((s (m-k) && t (m-k)) ^^ (s (m+k) && t (m+k))))

/-- Explicit ordinary convolution coefficient at degree 2m, before pairing
reflected indices. The correction monomial at degree 4m+1 is absent here. -/
def ordinaryMiddle (m : Nat) (s t : Nat → Bool) : Bool :=
  sigma (2*m+1) (fun j => (s (j-1) && t (2*m-(j-1))) ^^ (s (j-1) && t (j-1)))

private theorem sumAdd (a b : Nat) (f : Nat → Bool) :
    sigma (a+b) f = (sigma a f ^^ sigma b (fun i => f (a+i))) := by
  induction b with
  | zero => simp [sigma]
  | succ b ih =>
    rw [show a+(b+1)=(a+b)+1 by omega,sigma,ih,sigma]
    simp only [Nat.add_assoc,Bool.xor_assoc]

private theorem peelFirst (n : Nat) (f : Nat → Bool) :
    sigma (n+1) f=(f 1 ^^ sigma n (fun i => f (i+1))) := by
  rw [show n+1=1+n by omega,sumAdd]
  simp [sigma,Nat.add_comm]

private theorem reflectSum (n : Nat) (f : Nat → Bool) :
    sigma n f=sigma n (fun i => f (n+1-i)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sigma,peelFirst]
    simp only [Nat.add_sub_cancel,Nat.add_sub_add_right]
    rw [Bool.xor_comm (f (n+1))]
    exact congrArg (fun x => x ^^ f (n+1)) (ih f)

theorem ordinary_eq_paired (m : Nat) (s t : Nat → Bool) :
    ordinaryMiddle m s t=middleCoeff m s t := by
  let f := fun j => (s (j-1) && t (2*m-(j-1))) ^^ (s (j-1) && t (j-1))
  change sigma (2*m+1) f=_
  rw [show 2*m+1=m+(m+1) by omega,sumAdd,peelFirst,reflectSum m f]
  have center : f (m+1)=false := by
    simp [f,show 2*m-m=m by omega]
  simp only [center,Bool.false_xor]
  rw [← sx]
  apply congr_s
  intro i hi hb
  have a : m+1-i-1=m-i := by omega
  have b : 2*m-(m-i)=m+i := by omega
  have c : m+(i+1)-1=m+i := by omega
  have d : 2*m-(m+i)=m-i := by omega
  change (f (m+1-i) ^^ f (m+(i+1)))=_
  simp only [f,a,b,c,d]
  cases s (m-i) <;> cases s (m+i) <;> cases t (m-i) <;> cases t (m+i) <;> rfl

private theorem oddCount (m : Nat) : sigma m (fun _ => true) = decide (m%2=1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sigma,ih]
    by_cases h : m%2=1
    · have h' : ¬(m+1)%2=1 := by omega
      simp [h,h']
    · have h' : (m+1)%2=1 := by omega
      simp [h,h']

/-- The normalized inverse fold condition is explicitly the vanishing
of every nonconstant coefficient of the centered cyclic product. -/
theorem middle_fixed (m : Nat) (s t : Nat → Bool)
    (inv : ∀ k, 0<k → k≤m → productCoeff m (centered m s) (centered m t) k = false) :
    middleCoeff m s t = decide (m%2=1) := by
  let c := centered m s
  let q := centered m t
  have hx := halfProduct m c q
  have hz := congr_s m (productCoeff m c q) (fun _ => false) inv
  rw [sf] at hz
  have change := congr_s m _ (fun i => true ^^ ((c i ^^ q i) ^^ (c i && q i)))
    (fun i _ _ => (show
      (((s (m-i) && t (m+i)) ^^ (s (m+i) && t (m-i))) ^^
      ((s (m-i) && t (m-i)) ^^ (s (m+i) && t (m+i)))) =
      (true ^^ ((c i ^^ q i) ^^ (c i && q i))) from by
        simp only [c,q,centered]
        cases s (m-i) <;> cases s (m+i) <;> cases t (m-i) <;> cases t (m+i) <;> rfl))
  unfold middleCoeff
  rw [change,sx,← hx,hz,oddCount]
  simp

theorem middle73_zero (s t : Nat → Bool)
    (inv : ∀ k, 0<k → k≤36 → productCoeff 36 (centered 36 s) (centered 36 t) k = false) :
    middleCoeff 36 s t = false := middle_fixed 36 s t inv

#print axioms middle_fixed
end FoldMiddle
