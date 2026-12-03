import TraceShell

namespace AJT.GraphTransform
open AJT.TraceShell
abbrev Word := List F
local instance : Neg F := ⟨fun x => 0-x⟩

private theorem zeroLeft : ∀ x : F, 0+x = x := by decide
private theorem zeroRight : ∀ x : F, x+0 = x := by decide
private theorem mulZero : ∀ x : F, x*0 = 0 := by decide
private theorem mulComm : ∀ x y : F, x*y = y*x := by decide
private theorem addComm : ∀ x y : F, x+y = y+x := by decide

theorem dot_comm (u v : Word) : dot u v = dot v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a u ih => cases v <;> simp [dot, ih, mulComm]

/-- Matrix storage uses a list of columns. -/
def mv (m : Nat) : List Word → Word → Word
  | c::cs, s::xs => List.zipWith (fun a b => s*a+b) c (mv m cs xs)
  | _, _ => List.replicate m 0

def tmv (cs : List Word) (v : Word) : Word := cs.map (fun c => dot c v)

def Rect (m : Nat) (cs : List Word) : Prop := ∀ c ∈ cs, c.length = m

private theorem mv_len (m : Nat) (cs : List Word) (x : Word) (h : Rect m cs) :
    (mv m cs x).length = m := by
  induction cs generalizing x with
  | nil => simp [mv]
  | cons c cs ih =>
    have ht : Rect m cs := fun b hb => h b (by simp [hb])
    have hc := h c (by simp)
    cases x <;> simp [mv, ih _ ht, hc]

private theorem FA : ∀ a b c : F, (a+b)+c = a+(b+c) := by decide
private theorem FM : ∀ a b c : F, (a*b)*c = a*(b*c) := by decide
private theorem FD : ∀ a b c : F, a*(b+c)=a*b+a*c := by decide
private theorem FS : ∀ a b : F, a-b=a+(-b) := by decide
private theorem FN : ∀ a b : F, -(a+b) = (-a)+(-b) := by decide
private theorem FMN : ∀ a b : F, a*(-b)= -(a*b) := by decide
private theorem shuffle (a b c d : F) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [FA, FA, ← FA b c d, addComm b c, FA]

private theorem fma_field : ∀ a b s v t r : F,
    v*(s*a+b)+(s*t+r) = s*(v*a+t)+(v*b+r) := by
  intro a b s v t r
  rw [FD, FD, ← FM v, mulComm v s, FM]
  exact shuffle _ _ _ _

private theorem dot_fma (c b v : Word) (s : F) (h : c.length=b.length) :
    dot (List.zipWith (fun a d => s*a+d) c b) v = s*dot c v + dot b v := by
  induction c generalizing b v with
  | nil => cases b <;> simp_all [dot, mulZero]
  | cons a c ih =>
    cases b with
    | nil => simp at h
    | cons d b =>
      cases v <;> simp_all [dot, mulZero, fma_field]

private theorem dot_zero (m : Nat) (v : Word) : dot (List.replicate m 0) v = 0 := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih => cases v <;> simp [List.replicate_succ, dot, mulZero, ih]

theorem transpose_pairing (m : Nat) (cs : List Word) (v x : Word) (h : Rect m cs) :
    dot (mv m cs x) v = dot (tmv cs v) x := by
  induction cs generalizing x with
  | nil => simp [mv, tmv, dot, dot_zero]
  | cons c cs ih =>
    have ht : Rect m cs := fun b hb => h b (by simp [hb])
    cases x with
    | nil => simp [mv, tmv, dot, dot_zero]
    | cons s xs =>
      have hc : c.length = (mv m cs xs).length := (h c (by simp)).trans (mv_len m cs xs ht).symm
      simpa [mv, tmv, dot, dot_fma _ _ _ _ hc] using
        congrArg (fun t => s*dot c v + t) (ih xs ht)

/-- A linear integer sum of evaluations. -/
private structure AddSum (S : (Word → Int) → Int) : Prop where
  zero : S (fun _ => 0) = 0
  add : ∀ f g, S (fun x => f x + g x) = S f + S g
  scale : ∀ (c : Int) f, S (fun x => c * f x) = c * S f

private theorem shellLinear (n k : Nat) : AddSum (shellSum n k) := by
  induction n generalizing k with
  | zero => cases k <;> constructor <;> intros <;> simp [shellSum]
  | succ n ih =>
    cases k <;> constructor <;> intros <;>
      simp only [shellSum, (ih _).zero, (ih _).add, (ih _).scale, Int.mul_add, Int.zero_add, Int.add_zero] <;> ac_rfl

private theorem cubeLinear (n : Nat) : AddSum (cubeSum n) := by
  induction n with
  | zero => constructor <;> intros <;> rfl
  | succ n ih =>
    constructor <;> intros <;> simp only [cubeSum, ih.zero, ih.add, ih.scale, Int.mul_add, Int.zero_add, Int.add_zero] <;> ac_rfl

private theorem commuteCube (S : (Word → Int) → Int) (h : AddSum S) (n : Nat)
    (f : Word → Word → Int) :
    cubeSum n (fun x => S (f x)) = S (fun y => cubeSum n (fun x => f x y)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [cubeSum, h.add, ← ih]

private theorem cubeCongr (n : Nat) (f g : Word → Int)
    (h : ∀ x, x.length=n → f x=g x) : cubeSum n f = cubeSum n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    have aux (a : F) := ih (fun x => f (a::x)) (fun x => g (a::x))
      (fun x hx => h (a::x) (by simp [hx]))
    simp only [cubeSum, aux]

private theorem shellCongr (n k : Nat) (f g : Word → Int)
    (h : ∀ x, x.length=n → f x=g x) : shellSum n k f = shellSum n k g := by
  induction n generalizing k f g with
  | zero => cases k <;> simp [shellSum, h]
  | succ n ih =>
    have aux (a : F) (j : Nat) := ih j (fun x => f (a::x)) (fun x => g (a::x))
      (fun x hx => h (a::x) (by simp [hx]))
    cases k <;> simp only [shellSum, aux]

private theorem difference_step : ∀ u b x d e : F,
    x*(u-b) + (d-e) = (x*u+d)-(x*b+e) := by
  intro u b x d e
  simp only [FS, FD, FN, FMN]
  exact shuffle _ _ _ _

private theorem dot_sub (u b x : Word) (h : u.length=b.length) :
    dot (List.zipWith (·-·) u b) x = dot u x - dot b x := by
  induction u generalizing b x with
  | nil => cases b <;> simp_all [dot]
  | cons a u ih =>
    cases b with
    | nil => simp at h
    | cons c b => cases x <;> simp_all [dot, difference_step]

private theorem wt_sub (u b : Word) (h : u.length=b.length) :
    weight (List.zipWith (·-·) u b) = 0 ↔ u=b := by
  have sub_zero : ∀ r s : F, r-s=0 ↔ r=s := by decide
  induction u generalizing b with
  | nil => cases b <;> simp_all [weight]
  | cons a u ih =>
    cases b with
    | nil => simp at h
    | cons c b => by_cases ha : a=c <;> simp_all [weight, sub_zero]

private theorem trace_neg : ∀ x : F, trace (-x) = trace x := by decide
private theorem sub_neg : ∀ x y : F, x-y = -(y-x) := by decide
private theorem sub_add : ∀ x y : F, x-y = (-y)+x := by decide
private theorem zero_add : ∀ x : F, 0+x=x := by decide
private theorem add_zero : ∀ x : F, x+0=x := by decide
private theorem trace_sub (t d : F) : trace (t-d) = trace ((-t)+d) := by
  rw [sub_neg, trace_neg, sub_add]

def K (w : Word) (j : Nat) := kraw (zeros w) (weight w) j

def phase (m : Nat) (cs : List Word) (x u v : Word) : Int :=
  trace (dot x u - dot (mv m cs x) v)

private theorem shellFirst (m : Nat) (cs : List Word) (i j : Nat)
    (h : Rect m cs) (x : Word) (hx : x.length=cs.length) :
    shellSum cs.length i (fun u => shellSum m j (fun v => phase m cs x u v))
    = 4*(K x i * K (mv m cs x) j) := by
  have hv (u : Word) : shellSum m j (fun v => phase m cs x u v) =
      K (mv m cs x) j * trace (dot x u) := by
    have h0 := shellTrace (mv m cs x) j (-dot x u)
    simpa only [phase, trace_sub, mv_len m cs x h, trace_neg, K] using h0
  simp only [hv, (shellLinear _ _).scale]
  have hu := shellTrace x i 0
  simp only [zero_add, hx] at hu
  rw [hu]
  unfold K
  change _ * (_ * 4) = 4 * (_ * _)
  ac_rfl

private theorem cubeFirst (m : Nat) (cs : List Word) (u v : Word) (h : Rect m cs)
    (hu : u.length=cs.length) :
    cubeSum cs.length (fun x => phase m cs x u v) =
      if u = tmv cs v then 4*(5:Int)^cs.length else 0 := by
  have he : u.length=(tmv cs v).length := by simp [tmv,hu]
  let d := List.zipWith (·-·) u (tmv cs v)
  have hd : d.length=cs.length := by simp [d,he,tmv]
  have o := orthogonality d 0
  simp only [zero_add, hd] at o
  have eqp (x : Word) : phase m cs x u v = trace (dot d x) := by
    rw [phase, transpose_pairing _ _ _ _ h, dot_comm x u, ← dot_sub _ _ _ he]
  simp only [eqp, o]
  change (if weight (List.zipWith (·-·) u (tmv cs v)) = 0 then _ else _) = _
  simp [wt_sub _ _ he, trace, Int.mul_comm]

/-- The two split shell sums count precisely the pairs (u,v) with u=Aᵀv.
The left side sums the Krawtchouk product over all inputs of A. -/
theorem graphTransform (m : Nat) (cs : List Word) (h : Rect m cs) (i j : Nat) :
    cubeSum cs.length (fun x => K x i * K (mv m cs x) j) =
      (5:Int)^cs.length * shellSum cs.length i (fun u => shellSum m j
        (fun v => if u = tmv cs v then 1 else 0)) := by
  let S := shellSum cs.length i
  let T := shellSum m j
  have one := cubeCongr cs.length _ _ (shellFirst m cs i j h)
  have two : cubeSum cs.length (fun x => S (fun u => T (fun v => phase m cs x u v))) =
      S (fun u => T (fun v => cubeSum cs.length (fun x => phase m cs x u v))) := by
    rw [commuteCube S (shellLinear _ _)]
    exact congrArg S (funext (fun u => commuteCube T (shellLinear _ _) _ _))
  have aux (u : Word) (hu : u.length=cs.length) :
      T (fun v => cubeSum cs.length (fun x => phase m cs x u v)) =
      (4 * (5:Int)^cs.length) * T (fun v => if u = tmv cs v then 1 else 0) := by
    rw [← (shellLinear m j).scale]
    apply congrArg T
    funext v
    rw [cubeFirst m cs u v h hu]
    split <;> simp
  have three := shellCongr cs.length i _ _ aux
  change cubeSum cs.length (fun x => S (fun u => T (fun v => phase m cs x u v))) = _ at one
  rw [two] at one
  change S _ = S _ at three
  rw [three, (cubeLinear _).scale] at one
  change shellSum cs.length i _ = _ at one
  rw [(shellLinear _ _).scale, Int.mul_assoc] at one
  dsimp [T,S] at one
  exact Int.eq_of_mul_eq_mul_left (by decide : (4:Int)≠0) one.symm

#print axioms graphTransform
/-- Sum of the first b coefficients, indexed from zero. -/
def rangeSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | b+1, f => rangeSum b f + f b

private theorem rangeZero (b : Nat) : rangeSum b (fun _ => 0) = 0 := by
  induction b <;> simp_all [rangeSum]

theorem rangeEq (b : Nat) (f g : Nat → Int)
    (h : ∀ k, k<b → f k=g k) : rangeSum b f=rangeSum b g := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [rangeSum]
    rw [ih (fun k hk => h k (by omega)), h b (by omega)]

private theorem rangeSelect (b k : Nat) (c : Int) :
    rangeSum b (fun p => if p=k then c else 0) = if k<b then c else 0 := by
  induction b with
  | zero => simp [rangeSum]
  | succ b ih =>
    simp only [rangeSum, ih]
    split <;> split <;> split <;> omega

private theorem rangeCube (b n : Nat) (f : Nat → Word → Int) :
    rangeSum b (fun k => cubeSum n (f k)) = cubeSum n (fun x => rangeSum b (fun k => f k x)) := by
  induction b with
  | zero => simp only [rangeSum, (cubeLinear _).zero]
  | succ b ih => simp only [rangeSum, (cubeLinear _).add, ih]

private theorem weightLength (x : Word) : zeros x + weight x = x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => by_cases h : a=0 <;> simp [zeros, weight, h] <;> omega

/-- The split enumerator of the graph of the matrix. -/
def W (m : Nat) (cs : List Word) (p q : Nat) : Int :=
  cubeSum cs.length (fun x => if p=weight x ∧ q=weight (mv m cs x) then 1 else 0)

theorem splitMacWilliams (m : Nat) (cs : List Word) (h : Rect m cs) (i j : Nat) :
    rangeSum (cs.length+1) (fun p => rangeSum (m+1) (fun q =>
      (kraw (cs.length-p) p i * kraw (m-q) q j) * W m cs p q)) =
    (5:Int)^cs.length * shellSum cs.length i (fun u => shellSum m j
      (fun v => if u = tmv cs v then 1 else 0)) := by
  rw [← graphTransform _ _ h]
  simp only [W, ← (cubeLinear _).scale, rangeCube]
  apply cubeCongr
  intro x hx
  let y := mv m cs x
  have hy : y.length=m := mv_len m cs x h
  have hwx := weightLength x
  have hwy := weightLength y
  let c := K x i * K y j
  have cell (p q : Nat) :
      (kraw (cs.length-p) p i * kraw (m-q) q j) *
        (if p=weight x ∧ q=weight y then 1 else 0) =
      if p=weight x then (if q=weight y then c else 0) else 0 := by
    by_cases hp : p=weight x <;> by_cases hq : q=weight y <;> simp [hp, hq, c, K,
      (by omega : cs.length-weight x=zeros x), (by omega : m-weight y=zeros y)]
  have row (p : Nat) :
      rangeSum (m+1) (fun q =>
        (kraw (cs.length-p) p i * kraw (m-q) q j) *
        (if p=weight x ∧ q=weight y then 1 else 0)) =
      if p=weight x then c else 0 := by
    simp only [cell]
    by_cases hp : p=weight x <;> simp [hp, rangeSelect, rangeZero, (by omega : weight y<m+1)]
  change rangeSum (cs.length+1) _ = c
  rw [rangeEq _ _ _ (fun p _ => row p), rangeSelect]
  simp [show weight x<cs.length+1 by omega]

#print axioms splitMacWilliams
private theorem swapShell (S : (Word → Int) → Int) (h : AddSum S) (n k : Nat)
    (f : Word → Word → Int) :
    shellSum n k (fun x => S (f x)) = S (fun y => shellSum n k (fun x => f x y)) := by
  induction n generalizing f k with
  | zero => cases k <;> simp [shellSum, h.zero]
  | succ n ih => cases k <;> simp only [shellSum, h.add, ← ih]

private theorem pointShell (u : Word) (k : Nat) :
    shellSum u.length k (fun x => if x=u then 1 else 0) = if weight u=k then 1 else 0 := by
  induction u generalizing k with
  | nil => cases k <;> rfl
  | cons a u ih =>
    have point (a : F) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by
      revert a
      decide
    rcases point a with ha | ha | ha | ha | ha <;> subst a <;> cases k <;>
      simp (config := { decide := true }) [shellSum, weight, ih, (shellLinear _ _).zero]

/-- Count the transpose graph directly by its second-block shell. -/
def V (m : Nat) (cs : List Word) (i j : Nat) :=
  shellSum m j (fun v => if weight (tmv cs v)=i then (1:Int) else 0)

theorem groupedTransform (m : Nat) (cs : List Word) (h : Rect m cs) (i j : Nat) :
    rangeSum (cs.length+1) (fun p => rangeSum (m+1) (fun q =>
      (kraw (cs.length-p) p i * kraw (m-q) q j) * W m cs p q)) =
      (5:Int)^cs.length * V m cs i j := by
  rw [splitMacWilliams m cs h, swapShell _ (shellLinear _ _)]
  congr 1
  apply congrArg (shellSum m j)
  funext v
  simpa only [tmv, List.length_map] using pointShell (tmv cs v) i

#print axioms groupedTransform
end AJT.GraphTransform
